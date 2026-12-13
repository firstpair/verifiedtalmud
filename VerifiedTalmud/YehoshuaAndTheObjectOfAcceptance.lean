import VerifiedTalmud.Catalog
/-! 77b:8–9. Model the two needed components as blood and a qualifying second component. Under the proposed reply, accepting the altar portion adds a case only with blood available and the edible portion unavailable. If acceptance is observed despite the loss of the edible portion, the model requires both the blood and the alternative altar component. -/
namespace Talmud.YehoshuaAndTheObjectOfAcceptance
open Catalog

def paragraph8 : List String := ["השתא", "לימא", "מתני'", "דלא", "כרבי", "יהושע", "דכיון", "דאמר", "בעינן", "תרתי", "וציץ", "אאכילות", "לא", "מרצה", "היכי", "אתי", "בטומאה"]
def paragraph9 : List String := ["אפילו", "תימא", "רבי", "יהושע", "אלא", "קסבר", "רבי", "יהושע", "הציץ", "מרצה", "על", "העולין"]

def words : List String := paragraph8 ++ paragraph9
def sufficient (blood meat altar : Bool) := blood && (meat || altar)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 2 = ["כרבי", "יהושע"]) else
  false

theorem textualCase (b m : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 2 = ["בעינן", "תרתי"] ∧
     (words.drop 10).take 4 = ["וציץ", "אאכילות", "לא", "מרצה"] ∧
     (words.drop 25).take 4 = ["הציץ", "מרצה", "על", "העולין"]) ∧
    (sufficient b m true ≠ sufficient b m false ↔ b = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence (b a : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 3 = ["היכי", "אתי", "בטומאה"] ∧
     (words.drop 17).take 4 = ["אפילו", "תימא", "רבי", "יהושע"] ∧
     (words.drop 26).take 3 = ["מרצה", "על", "העולין"]) ∧
    (sufficient b false a = true ↔ b = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

end Talmud.YehoshuaAndTheObjectOfAcceptance
