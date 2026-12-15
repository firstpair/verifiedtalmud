import VerifiedTalmud.Catalog
/-! 23b:10. Present counts everyone, principals the mourners or grooms. Rabbi Yitzḥak, citing Rabbi Yoḥanan: ten are needed besides the mourners. For the grooms’ blessing ten are needed and the grooms are counted among them. -/
namespace Talmud.MournersNotCountedGroomsCounted
open Catalog

def words : List String := ["ואין", "אומרים", "ברכת", "אבלים", "וברכת", "חתנים", "(וכו'):", "מאי", "ברכת", "אבלים", "ברכת", "רחבה", "דא\"ר", "יצחק", "א\"ר", "יוחנן", "ברכת", "אבלים", "בעשרה", "ואין", "אבלים", "מן", "המנין", "ברכת", "חתנים", "בעשרה", "וחתנים", "מן", "המנין:"]

abbrev quorum (mourners : Bool) (present principals : Nat) : Bool := if mourners then decide (10 ≤ present - principals) else decide (10 ≤ present)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 13).take 1 = ["יצחק"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 7 = ["ברכת", "אבלים", "בעשרה", "ואין", "אבלים", "מן", "המנין"]) ∧
    (quorum true 11 2 = false ∧ quorum true 12 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 5 = ["ברכת", "חתנים", "בעשרה", "וחתנים", "מן"]) ∧
    (quorum false 10 1 = true ∧ quorum false 9 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournersNotCountedGroomsCounted
