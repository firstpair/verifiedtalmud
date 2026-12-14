import VerifiedTalmud.Catalog
/-! 46b:11–12. A true flag marks Rabbi Eliezer’s prohibition and a false flag the first teaching. The flag records that the act preceded the pregnancy. -/
namespace Talmud.OffspringForAltar
open Catalog

def paragraph11 : List String := ["אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן", "ת\"ש", "כל", "האסורין", "לגבי", "מזבח", "ולדותיהן", "מותרים", "ותני", "עלה", "רבי", "אליעזר", "אוסר"]
def paragraph12 : List String := ["ולאו", "אתמר", "עלה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מחלוקת", "כשנרבעו", "ולבסוף", "עיברו"]

def words : List String := paragraph11 ++ paragraph12
abbrev offspringFit (strict : Bool) := !strict
abbrev disputed (actBeforePregnancy : Bool) := actBeforePregnancy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 3 = ["רבי", "אליעזר", "אוסר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 25).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 11).take 2 = ["ולדותיהן", "מותרים"] ∧
     (words.drop 15).take 3 = ["רבי", "אליעזר", "אוסר"]) ∧
    (offspringFit a ≠ offspringFit b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 28).take 4 = ["מחלוקת", "כשנרבעו", "ולבסוף", "עיברו"]) ∧
    (disputed s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OffspringForAltar
