import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DistantReport
open Catalog

/- SOURCE: Pesachim 4a:1–2.
MODELING: Hiyya’s conduct supports counting part of the day for a distant report. Count discrete elapsed units, including any positive part. Compare with waiting for a full day of arbitrary positive length. -/

def sufficient (p : Person) (start : Nat) (stop : Nat) := p=«rabbi-chiyya» ∧ (start<stop)

def attribution1 : List String := ["רב", "בר", "אחוה", "דר'", "חייא", "ובר", "אחתיה", "כי", "סליק", "להתם", "אמר", "ליה", "אייבו", "קיים", "אמר", "ליה", "אימא", "קיימת", "אמר", "ליה", "אימא", "קיימת", "אמר", "ליה", "אייבו", "קיים"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution1.drop 0).take 3 = ["רב", "בר", "אחוה"]) else
  if p = «ayevu-father-of-rav» then decide ((attribution1.drop 12).take 4 = ["אייבו", "קיים", "אמר", "ליה"]) else
  if p = «imma-mother-of-rav» then decide ((attribution1.drop 16).take 5 = ["אימא", "קיימת", "אמר", "ליה", "אימא"]) else
  false

theorem criterion (start : Nat) (stop : Nat) (day : Nat) : (participant «rav» = true ∧
     participant «ayevu-father-of-rav» = true ∧
     participant «imma-mother-of-rav» = true) ∧
    (sufficient «rabbi-chiyya» start stop ∧ ¬(start+day≤stop) ↔ 0<stop-start ∧ stop-start<day) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient at *
  grind

theorem consequence (start : Nat) (stop : Nat) : (participant «rav» = true ∧
     participant «ayevu-father-of-rav» = true ∧
     participant «imma-mother-of-rav» = true) ∧
    (¬sufficient «rabbi-chiyya» start stop ∧ sufficient «rabbi-chiyya» start (stop+1) ↔ start=stop) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient at *
  grind

end Talmud.DistantReport
