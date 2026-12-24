# Cryptographic Timestamp Proof — paper_three-way-chromatin-cooperativity (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_three-way-chromatin-cooperativity (v2)`
- **Proof Package Generated:** `2026-12-24 06:06:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `18005bad1cbe6672689c780734c506454e2fccb6bfb11bed6ad42a899dfc5367`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 06:06:11 UTC** (signed by DigiCert, serial `0x027A97D5C88BB9F96FC1BF721160E3F7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 06:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `three_way_chromatin_cooperativity_v2.pdf` | 762,734 | `5dcfa9f09002ef896b7a7cc9c5bccc8547d24f626bb196f326ad4417513b711b` |
| `three_way_chromatin_cooperativity_v2.tex` | 85,302 | `e29581e752d54f1accbeab10e3b060e5312def6a82f3abc80ce567331cfd2515` |
| `three_way_chromatin_cooperativity_v2_source.zip` | 172,534 | `f3b3263982550ac96e7842e00a73811c0fe7450dea5819e5fab4fc070a4a3640` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `18005bad1cbe6672689c780734c506454e2fccb6bfb11bed6ad42a899dfc5367`) at **`2026-12-24 06:06:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `three_way_chromatin_cooperativity_v2.pdf.tsr` certifies `three_way_chromatin_cooperativity_v2.pdf` (SHA-256 `5dcfa9f09002ef896b7a7cc9c5bccc8547d24f626bb196f326ad4417513b711b`) at **`2026-12-24 06:06:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `18005bad1cbe6672689c780734c506454e2fccb6bfb11bed6ad42a899dfc5367`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `three_way_chromatin_cooperativity_v2.pdf.ots` certifies `three_way_chromatin_cooperativity_v2.pdf` (SHA-256 `5dcfa9f09002ef896b7a7cc9c5bccc8547d24f626bb196f326ad4417513b711b`) — **Pending Bitcoin confirmation — submitted 2026-12-24 06:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25454808
- **GitHub:** https://github.com/david44hello/paper_three-way-chromatin-cooperativity/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25454808`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_three-way-chromatin-cooperativity/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_three-way-chromatin-cooperativity`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_three-way-chromatin-cooperativity (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `three_way_chromatin_cooperativity_v2.pdf` and `three_way_chromatin_cooperativity_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
