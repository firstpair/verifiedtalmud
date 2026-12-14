import VerifiedTalmud.Catalog
/-! 31a:10–11. Shmuel: one who takes a vessel to examine is liable even for an accident, so he holds the benefit is the buyer’s. The flags mark the buyer’s benefit and taking the item to examine. He sells for less than the value but not at value. With a value of 10, a price of 9 is allowed and a price of 10 is not. -/
namespace Talmud.VesselTakenToExamine
open Catalog

def paragraph10 : List String := ["גמ׳", "אמר", "שמואל", "הלוקח", "כלי", "מן", "האומן", "לבקרו", "ונאנס", "בידו", "חייב", "אלמא", "קסבר", "הנאת", "לוקח", "היא"]
def paragraph11 : List String := ["תנן", "שאיני", "נהנה", "מישראל", "מוכר", "בפחות", "אבל", "שווה", "בשווה", "לא", "ואי", "הנאת", "לוקח", "היא", "אפילו", "שוה", "בשוה", "מתניתין", "בזבינא", "דרמי", "על", "אפיה"]

def words : List String := paragraph10 ++ paragraph11
abbrev liableForAccident (buyerBenefit inspecting : Bool) := buyerBenefit && inspecting
abbrev permittedSale (price value : Nat) : Bool := price < value

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 3 = ["אמר", "שמואל", "הלוקח"]) else
  false

theorem textualCase (b i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 8 = ["הלוקח", "כלי", "מן", "האומן", "לבקרו", "ונאנס", "בידו", "חייב"]) ∧
    (liableForAccident b i = true ↔ b = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 6 = ["מוכר", "בפחות", "אבל", "שווה", "בשווה", "לא"]) ∧
    (permittedSale 9 10 = true ∧ permittedSale 10 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselTakenToExamine
