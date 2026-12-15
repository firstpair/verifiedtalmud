import VerifiedTalmud.Catalog
/-! 9a:5. The elder asks Rabbi Yoḥanan under a scriptural-cycle premise. The first branch allows no pregnancy exception. This records the question. The second branch treats the presumed cessation during pregnancy as relevant. Keep both branches available without deciding the question here. -/
namespace Talmud.TheEldersPregnancyQuestion
open Catalog

def words : List String := ["בעא", "מיניה", "ההוא", "סבא", "מר'", "יוחנן", "הגיע", "עת", "וסתה", "בימי", "עבורה", "ולא", "בדקה", "מהו", "קא", "מיבעיא", "לי", "אליבא", "דמ\"ד", "וסתות", "דאורייתא", "מאי", "כיון", "דוסתות", "דאורייתא", "בעיא", "בדיקה", "או", "דלמא", "כיון", "דדמיה", "מסולקין", "לא", "בעיא", "בדיקה"]

abbrev checkDue (fixedCycle allowance pregnancy : Bool) := fixedCycle && !(allowance && pregnancy)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["מר'", "יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 8 = ["הגיע", "עת", "וסתה", "בימי", "עבורה", "ולא", "בדקה", "מהו"] ∧
     (words.drop 22).take 5 = ["כיון", "דוסתות", "דאורייתא", "בעיא", "בדיקה"]) ∧
    (checkDue true false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 8 = ["או", "דלמא", "כיון", "דדמיה", "מסולקין", "לא", "בעיא", "בדיקה"]) ∧
    (checkDue c true p ≠ checkDue c false p ↔ c = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.TheEldersPregnancyQuestion
