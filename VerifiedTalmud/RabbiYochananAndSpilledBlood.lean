import VerifiedTalmud.Catalog
/-! 27a:14. If blood placed not in its place is not as though in its place, it is like blood spilled from the vessel, which the priest gathers and sprinkles again; the flags mark whether misplaced blood counts and whether the blood is regarded as spilled. Rabbi Yoḥanan, who holds that blood placed not in its place does not count; anyone the model marks as the one challenged is he. -/
namespace Talmud.RabbiYochananAndSpilledBlood
open Catalog

def words : List String := ["ורבי", "יוחנן", "אי", "שלא", "במקומו", "לאו", "כמקומו", "דמי", "ליהוי", "כי", "נשפך", "מן", "הכלי", "על", "הרצפה", "ויאספנו"]

abbrev resprinkle (misplacedCounts spilled : Bool) : Bool := !misplacedCounts && spilled
abbrev challenged (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 8 = ["ליהוי", "כי", "נשפך", "מן", "הכלי", "על", "הרצפה", "ויאספנו"]) ∧
    (resprinkle false true = true ∧ resprinkle true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 2 = ["ורבי", "יוחנן"]) ∧
    (∀ p : Person, challenged p = true → p = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RabbiYochananAndSpilledBlood
