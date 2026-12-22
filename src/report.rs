//! The report page: one HTML file with everything inside, so it can be opened anywhere.

use crate::check::FileReport;

const CSS: &str = include_str!("../assets/report.css");
const JS: &str = include_str!("../assets/report.js");
const FONTS: [(&str, &str, &str, &[u8]); 4] = [
    ("Fraunces", "normal", "600", include_bytes!("../assets/fonts/fraunces-latin.woff2")),
    ("Fraunces", "italic", "600", include_bytes!("../assets/fonts/fraunces-latin-italic.woff2")),
    ("Nunito Sans", "normal", "400 800", include_bytes!("../assets/fonts/nunito-sans-latin.woff2")),
    ("JetBrains Mono", "normal", "400 600", include_bytes!("../assets/fonts/jetbrains-mono-latin.woff2")),
];

fn base64(b: &[u8]) -> String {
    const A: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut s = String::with_capacity(b.len() * 4 / 3 + 4);
    for c in b.chunks(3) {
        let n = (c[0] as u32) << 16 | (*c.get(1).unwrap_or(&0) as u32) << 8 | *c.get(2).unwrap_or(&0) as u32;
        for i in 0..4 {
            s.push(if i <= c.len() { A[(n >> (18 - 6 * i) & 63) as usize] as char } else { '=' });
        }
    }
    s
}

pub fn html(files: &[FileReport]) -> String {
    let fonts: String = FONTS
        .iter()
        .map(|(n, s, w, b)| {
            format!(
                "@font-face{{font-family:\"{n}\";font-style:{s};font-weight:{w};font-display:swap;src:url(data:font/woff2;base64,{}) format(\"woff2\")}}\n",
                base64(b)
            )
        })
        .collect();
    // `<` never appears in the data as itself, so nothing in the code can end the script.
    let data = serde_json::to_string(files).unwrap().replace('<', "\\u003c");
    format!(
        r##"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>REFORGE report</title>
<style>
{fonts}{CSS}</style>
</head>
<body>
<div class="wrap">
<header class="bar">
<div class="logo"><svg viewBox="0 0 32 32" fill="none" stroke-linecap="round" aria-hidden="true"><rect x="2" y="2" width="28" height="28" rx="9" fill="var(--honey-wash)"/><path d="M9 9l14 14" stroke="var(--honey)" stroke-width="3.6"/><path d="M23 9L9 23" stroke="var(--honey-ink)" stroke-width="3.6"/></svg>REFORGE</div>
<button class="pill" type="button">Dark theme</button>
</header>
<main>
<section class="hero">
<div class="rise"><h1></h1><p class="lead"></p></div>
<div class="cloth rise" style="--i:1"></div>
</section>
<div class="work">
<nav class="side" aria-label="Functions"><input type="search" placeholder="Find a function" aria-label="Find a function"><div class="list"></div></nav>
<article class="card" aria-live="polite"></article>
</div>
</main>
<footer>Matching means the two versions agreed on the inputs that were tried. Inputs nobody tried may still differ.</footer>
</div>
<noscript>This report needs JavaScript to show its results.</noscript>
<script type="application/json" id="data">{data}</script>
<script>
{JS}</script>
</body>
</html>
"##
    )
}

#[cfg(test)]
mod tests {
    #[test]
    fn base64_pads() {
        assert_eq!(super::base64(b"forged"), "Zm9yZ2Vk");
        assert_eq!(super::base64(b"forg"), "Zm9yZw==");
        assert_eq!(super::base64(b"forge"), "Zm9yZ2U=");
    }
}
