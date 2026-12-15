import VerifiedTalmud.Catalog
/-! 8b:8–10. Views are numbered: 1 Ḥizkiya, who combines only animal with animal; 2 Rabbi Yoḥanan, who combines only money with money; 3 the ruling under discussion, which combines both. The flag says the combination is by money. The ruling matches neither named view. The numbers are the value of the required measure of the first eating and the non-sacred money spent. The value of the first eating must be covered by non-sacred money; the rest may come from second tithe. -/
namespace Talmud.CombiningTithedMoneyForTheFestival
open Catalog

def paragraph8 : List String := ["כמאן", "דלא", "כחזקיה", "ודלא", "כרבי", "יוחנן"]
def paragraph9 : List String := ["וכי", "תימא", "אמוראי", "הוא", "דפליגי", "מתנייתא", "לא", "פליגי", "והא", "קתני", "אכילה", "ראשונה", "מן", "החולין"]
def paragraph10 : List String := ["מאי", "אכילה", "ראשונה", "שיעור", "דמי", "אכילה", "ראשונה", "מן", "החולין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev combines (view : Nat) (byMoney : Bool) : Bool := if view = 1 then !byMoney else if view = 2 then byMoney else true
abbrev firstEatingFunded (measure fromNonSacred : Nat) : Bool := decide (measure ≤ fromNonSacred)

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 3 = ["כמאן", "דלא", "כחזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 3 = ["ודלא", "כרבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["כמאן", "דלא", "כחזקיה", "ודלא", "כרבי", "יוחנן"]) ∧
    (combines 3 b = true ∧ combines 1 true = false ∧ combines 2 false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m k : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 6 = ["שיעור", "דמי", "אכילה", "ראשונה", "מן", "החולין"]) ∧
    (firstEatingFunded m (m + k) = true ∧ firstEatingFunded (k + 1) k = false) := by
  refine ⟨by decide, ?_⟩
  simp [firstEatingFunded]

end Talmud.CombiningTithedMoneyForTheFestival
