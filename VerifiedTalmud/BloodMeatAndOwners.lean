import VerifiedTalmud.Catalog
/-! 83a:2–3. The flags mark blood brought inside and meat taken out. The flag marks a disqualification that concerns the owners. -/
namespace Talmud.BloodMeatAndOwners
open Catalog

def paragraph2 : List String := ["אמרו", "לו", "חטאת", "שנכנס", "דמה", "לפני", "ולפנים", "מנין", "אמר", "להן", "(ויקרא", "י,", "יח)", "הן", "לא", "הובא", "את", "דמה", "אל", "הקדש", "פנימה", "מכלל", "דאי", "נפיק", "איהי", "א\"נ", "עייל", "דמה", "בשריפה"]
def paragraph3 : List String := ["ורבי", "יוחנן", "סבר", "דם", "ובשר", "חדא", "מילתא", "היא", "בעלים", "מלתא", "אחריתי", "היא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev burned (bloodEntered meatLeft : Bool) := bloodEntered || meatLeft
abbrev oneMatter (concernsOwners : Bool) := !concernsOwners

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (b m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 3 = ["עייל", "דמה", "בשריפה"]) ∧
    (burned b m = true ↔ b = true ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 9 = ["דם", "ובשר", "חדא", "מילתא", "היא", "בעלים", "מלתא", "אחריתי", "היא:"]) ∧
    (oneMatter o = false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BloodMeatAndOwners
