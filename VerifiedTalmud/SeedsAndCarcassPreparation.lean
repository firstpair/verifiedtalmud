import VerifiedTalmud.Catalog
/-! 105a:8–9. A true flag marks something that will eventually convey severe impurity. Apply the same test to both items. -/
namespace Talmud.SeedsAndCarcassPreparation
open Catalog

def paragraph8 : List String := ["בשלמא", "לרבי", "מאיר", "כדתנא", "דבי", "ר'", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "(ויקרא", "יא,", "לז)", "על", "כל", "זרע", "זרוע"]
def paragraph9 : List String := ["מה", "זרעים", "שאין", "סופן", "ליטמא", "טומאה", "חמורה", "וצריכין", "הכשר", "אף", "כל", "שאין", "סופן", "ליטמא", "טומאה", "חמורה", "צריכין", "הכשר", "יצתה", "נבלת", "עוף", "טהור", "שסופה", "ליטמא", "טומאה", "חמורה", "ואין", "צריכה", "הכשר"]

def words : List String := paragraph8 ++ paragraph9
abbrev needsPreparation (severeLater : Bool) := !severeLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["מאיר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 4 = ["על", "כל", "זרע", "זרוע"] ∧
     (words.drop 18).take 9 = ["מה", "זרעים", "שאין", "סופן", "ליטמא", "טומאה", "חמורה", "וצריכין", "הכשר"]) ∧
    (needsPreparation s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 36).take 11 = ["יצתה", "נבלת", "עוף", "טהור", "שסופה", "ליטמא", "טומאה", "חמורה", "ואין", "צריכה", "הכשר"]) ∧
    (needsPreparation a ≠ needsPreparation b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SeedsAndCarcassPreparation
