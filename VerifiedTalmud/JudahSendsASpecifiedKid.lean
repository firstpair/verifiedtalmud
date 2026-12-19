import VerifiedTalmud.Catalog
/-! 113a:20. In Rabbi Elazar’s inference the explicit mention of goats selects only that kind among the three under discussion. The answer continues at 113b:1. Removing the qualifier extends the category to cattle and sheep. -/
namespace Talmud.JudahSendsASpecifiedKid
open Catalog

def words : List String := ["גמ׳", "מנא", "הני", "מילי", "א\"ר", "אלעזר", "אמר", "קרא", "(בראשית", "לח,", "כ)", "וישלח", "יהודה", "את", "גדי", "העזים"]

def context113bp1 : List String := ["כאן", "גדי", "עזים", "הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"]
inductive Kind where
  | goat | cattle | sheep
  deriving DecidableEq
def included (specified : Bool) (k : Kind) := !specified || decide (k = .goat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 3 = ["אלעזר", "אמר", "קרא"]) else
  if p = «judah» then decide ((words.drop 11).take 2 = ["וישלח", "יהודה"]) else
  false

theorem textualCase (k : Kind) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «judah» = true ∧
     (words.drop 11).take 5 = ["וישלח", "יהודה", "את", "גדי", "העזים"]) ∧
    ((context113bp1.drop 0).take 13 = ["כאן", "גדי", "עזים", "הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"] ∧ (included true k = true ↔ k = .goat)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Kind) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «judah» = true ∧
     (words.drop 1).take 3 = ["מנא", "הני", "מילי"] ∧
     (words.drop 13).take 3 = ["את", "גדי", "העזים"]) ∧
    ((context113bp1.drop 0).take 13 = ["כאן", "גדי", "עזים", "הא", "כל", "מקום", "שנאמר", "גדי", "סתם", "אפילו", "פרה", "ורחל", "במשמע"] ∧ (included false k ≠ included true k ↔ k = .cattle ∨ k = .sheep)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.JudahSendsASpecifiedKid
