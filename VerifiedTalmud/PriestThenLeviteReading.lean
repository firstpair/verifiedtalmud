import VerifiedTalmud.Catalog
/-! 59b:6–7. A true flag marks a priest and a false flag a Levite. The turn numbers encode “a priest first and then a Levite”. Both verses name the priests before the sons of Levi, so the same turn numbers serve for both derivations. -/
namespace Talmud.PriestThenLeviteReading
open Catalog

def paragraph6 : List String := ["גמ׳", "מנה\"מ", "אמר", "רב", "מתנה", "דאמר", "קרא", "(דברים", "לא,", "ט)", "ויכתוב", "משה", "את", "התורה", "הזאת", "ויתנה", "אל", "הכהנים", "בני", "לוי", "אטו", "אנא", "לא", "ידענא", "דכהנים", "בני", "לוי", "נינהו", "אלא", "כהן", "ברישא", "והדר", "לוי"]
def paragraph7 : List String := ["רבי", "יצחק", "נפחא", "אמר", "מהכא", "(דברים", "כא,", "ה)", "ונגשו", "הכהנים", "בני", "לוי", "אטו", "אנן", "לא", "ידעינן", "דכהנים", "בני", "לוי", "נינהו", "אלא", "כהן", "ברישא", "והדר", "לוי"]

def words : List String := paragraph6 ++ paragraph7
abbrev turn (priest : Bool) : Nat := if priest then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 3).take 2 = ["רב", "מתנה"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((words.drop 34).take 2 = ["יצחק", "נפחא"]) else
  if p = «moses» then decide ((words.drop 10).take 2 = ["ויכתוב", "משה"]) else
  false

theorem textualCase (p q : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 28).take 5 = ["אלא", "כהן", "ברישא", "והדר", "לוי"]) ∧
    (turn p < turn q ↔ p = true ∧ q = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 41).take 4 = ["ונגשו", "הכהנים", "בני", "לוי"]) ∧
    (turn true = 1 ∧ turn false = 2 ∧ turn p ≤ 2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriestThenLeviteReading
