import VerifiedTalmud.Catalog
/-! 5b:18–20. Through three verbal analogies: “there”, “generations” and “to be kept”, one for each item, three in all. Rav Pappa: with pure balsam, not with the hidden anointing oil. The flag marks anointing with the sacred oil. -/
namespace Talmud.ThereAndThereGenerationsAndKeeping
open Catalog

def paragraph18 : List String := ["ואמר", "רבי", "אלעזר", "אתיא", "שם", "שם"]
def paragraph19 : List String := ["אתיא", "דורות", "דורות"]
def paragraph20 : List String := ["אתיא", "משמרת", "משמרת", "אמר", "רב", "פפא", "באפרסמא", "דכיא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev analogies (there generations keeping : Nat) : Nat := there + generations + keeping
abbrev anointedWith (sacredOil : Bool) : Bool := !sacredOil
abbrev deriver : Person := «rabbi-elazar-b-pedat»
abbrev explainer : Person := «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 6 = ["ואמר", "רבי", "אלעזר", "אתיא", "שם", "שם"]) ∧
    (deriver = «rabbi-elazar-b-pedat» ∧ analogies 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 5 = ["אמר", "רב", "פפא", "באפרסמא", "דכיא"]) ∧
    (explainer = «rav-pappa» ∧ anointedWith false = true ∧ anointedWith true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThereAndThereGenerationsAndKeeping
