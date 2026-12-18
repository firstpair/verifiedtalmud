import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:1–2. The aligned dialogue and 36a:3 identify Abaye and Rav Dimi. Measure both quantities during the same half-loaf interval. Rav Dimi counts the forbidden portion alone. Abaye challenges the rule. The Hebrew reads Rabbi Elazar and the aligned edition reads Rabbi Eliezer. Keep a passage-specific entry. Only additional forbidden material within the same interval can fill a shortfall. -/
namespace Talmud.DimiAndTheMeasuredOliveBulk
open Catalog

def paragraph1 : List String := ["לאו", "משום", "דהיתר", "מצטרף", "לאיסור", "אמר", "ליה", "לא", "מאי", "כזית", "דאיכא", "כזית", "בכדי", "אכילת", "פרס"]
def paragraph2 : List String := ["ואכילת", "פרס", "דאורייתא", "היא", "א\"ל", "אין", "אי", "הכי", "אמאי", "פליגי", "רבנן", "עליה", "דרבי", "אלעזר", "בכותח", "הבבלי"]

def words : List String := paragraph1 ++ paragraph2
abbrev combined1445 (threshold forbidden permitted : Nat) := threshold ≤ forbidden + permitted
abbrev alone1445 (threshold forbidden : Nat) := threshold ≤ forbidden

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 5).take 2 = ["אמר", "ליה"]) else
  if p = «abaye» then decide ((words.drop 15).take 1 = ["ואכילת"]) else
  if p = «kutah-dispute-nazir» then decide ((words.drop 27).take 2 = ["דרבי", "אלעזר"]) else
  false

theorem textualCase (u f p : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «kutah-dispute-nazir» = true ∧
     (words.drop 0).take 5 = ["לאו", "משום", "דהיתר", "מצטרף", "לאיסור"] ∧
     (words.drop 7).take 8 = ["לא", "מאי", "כזית", "דאיכא", "כזית", "בכדי", "אכילת", "פרס"]) ∧
    ((combined1445 u f p ∧ ¬alone1445 u f) ↔ f < u ∧ u-f ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold combined1445 alone1445
  omega

theorem consequence (f u d : Nat) :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «kutah-dispute-nazir» = true ∧
     (words.drop 15).take 4 = ["ואכילת", "פרס", "דאורייתא", "היא"] ∧
     (words.drop 21).take 10 = ["אי", "הכי", "אמאי", "פליגי", "רבנן", "עליה", "דרבי", "אלעזר", "בכותח", "הבבלי"]) ∧
    (f < u → (alone1445 u (f+d) ↔ u-f ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold alone1445
  omega

end Talmud.DimiAndTheMeasuredOliveBulk
