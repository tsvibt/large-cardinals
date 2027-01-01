# KaTeX 0.19.1

Written by Claude (claude-opus-5-6) on 2027-01-01 from the record of the download and from a comparison of checksums. Not peer reviewed.

KaTeX turns LaTeX into MathML while the site is built. It is the only code of another project that the site uses. It is not part of a build: no page loads it.

- Package: `katex` on the npm registry, version 0.19.1, published on 2026-10-23 and fetched on 2027-01-01. Releases younger than 14 days are not taken, so the newer versions of that week were left out.
- Archive: `https://registry.npmjs.org/katex/-/katex-0.19.1.tgz`. Its SHA-512 agreed with the record of the registry: `sha512-jG8uKntjSEcm2EpQOh0XturpPuuC9r3Sq5HLHdsFdWZT27E672SF19QEi+of0/YeOy15lDgRhKvr5614uRrEfA==`.
- Upstream: https://github.com/KaTeX/KaTeX and https://katex.org. License: MIT, in `LICENSE`.
- Kept here, unchanged: `dist/katex.mjs`, the version that people can read, and `LICENSE`.
- Left out, because MathML made at build time needs none of them: `katex.min.js`, `katex.min.css`, `contrib/auto-render.min.js`, the fonts, and the rest of the package.
- Nothing was installed, and no script of the package was run except `katex.mjs` itself. A search of `katex.mjs` found no network call and no `eval`.

`SHA256SUMS` lists the three other files of this folder as they are here. The build stops, and the checks fail, when a file is changed, missing or added. To take a new version, replace the files, check the archive against the registry, and write this page and the sums again.
