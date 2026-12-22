//! Finds clang and rustc, and runs them.

use std::path::{Path, PathBuf};
use std::process::Command;

pub struct Tools {
    pub clang: PathBuf,
    pub rustc: PathBuf,
    /// `-I` and `-D`, for reading and building the old C.
    pub flags: Vec<String>,
}

fn on_path(exe: &str) -> Option<PathBuf> {
    std::env::split_paths(&std::env::var_os("PATH")?).map(|p| p.join(exe)).find(|p| p.is_file())
}

impl Tools {
    pub fn find() -> Result<Tools, String> {
        let clang = std::env::var_os("REFORGE_CLANG")
            .map(PathBuf::from)
            .or_else(|| {
                ["C:/Program Files", "C:/Program Files (x86)"]
                    .iter()
                    .flat_map(|r| ["Community", "Professional", "Enterprise", "BuildTools"].map(|e| (r, e)))
                    .map(|(r, e)| {
                        PathBuf::from(format!("{r}/Microsoft Visual Studio/2022/{e}/VC/Tools/Llvm/x64/bin/clang.exe"))
                    })
                    .find(|p| p.is_file())
            })
            .or_else(|| on_path("clang.exe"))
            .ok_or("clang not found: install the Clang part of Visual Studio 2022, or set REFORGE_CLANG")?;
        let rustc = std::env::var_os("REFORGE_RUSTC")
            .map(PathBuf::from)
            .or_else(|| on_path("rustc.exe"))
            .or_else(|| {
                let p = PathBuf::from(std::env::var_os("USERPROFILE")?).join(".cargo/bin/rustc.exe");
                p.is_file().then_some(p)
            })
            .ok_or("rustc not found: install Rust, or set REFORGE_RUSTC")?;
        Ok(Tools { clang, rustc, flags: vec![] })
    }

    pub fn clang(&self, dir: &Path, args: &[&str]) -> Result<(), String> {
        let out = Command::new(&self.clang)
            .current_dir(dir)
            .args(args)
            .output()
            .map_err(|e| format!("cannot run clang: {e}"))?;
        if out.status.success() {
            Ok(())
        } else {
            // The linker writes its errors to the normal output.
            let said = String::from_utf8_lossy(&out.stdout);
            let linker: String = said.lines().filter(|l| l.contains(" error ")).map(|l| format!("{l}\n")).collect();
            Err(format!("clang {}:\n{linker}{}", args.join(" "), String::from_utf8_lossy(&out.stderr)))
        }
    }

    /// Builds a small exe with no C library, no symbols and `start` as its entry.
    pub fn exe(&self, dir: &Path, source: &str, out: &str, level: &str) -> Result<(), String> {
        let mut a = vec![level, "-w", "-std=c11", "-fno-stack-protector", "-mno-stack-arg-probe", "-nostdlib"];
        for l in ["/entry:start", "/subsystem:console", "/dynamicbase"] {
            a.extend(["-Xlinker", l]);
        }
        a.extend([source, "-o", out]);
        self.clang(dir, &a)
    }

    /// Runs rustc. On failure, returns its messages as JSON lines.
    pub fn rustc(&self, dir: &Path, args: &[&str]) -> Result<(), String> {
        let out = Command::new(&self.rustc)
            .current_dir(dir)
            .args(args)
            .arg("--error-format=json")
            .output()
            .map_err(|e| format!("cannot run rustc: {e}"))?;
        if out.status.success() {
            Ok(())
        } else {
            Err(String::from_utf8_lossy(&out.stderr).into_owned())
        }
    }
}
