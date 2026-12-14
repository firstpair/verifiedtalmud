import VerifiedTalmud.Catalog
/-! 122a:22. Ruling 1 is a calf in its first year. Ruling 2 is one that still nurses. Both conditions together. The paragraph raises this as a question and does not settle it here. -/
namespace Talmud.TenderCalfAge
open Catalog

def words : List String := ["ועור", "הראש", "וכו':", "וכמה", "עגל", "הרך", "עולא", "אמר", "בן", "שנתו", "ר'", "יוחנן", "אמר", "כל", "זמן", "שיונק", "איבעיא", "להו", "היכי", "קאמר", "עולא", "בן", "שנתו", "והוא", "שיונק"]

abbrev ruling (p : Person) : Option Nat := if p = «ulla» then some 1 else if p = «rabbi-yochanan-b-napacha» then some 2 else none
abbrev tender (inFirstYear nursing : Bool) := inFirstYear && nursing

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 6).take 2 = ["עולא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 4 = ["עולא", "אמר", "בן", "שנתו"]) ∧
    (ruling «ulla» = some 1 ∧ ruling «rabbi-yochanan-b-napacha» = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y n : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 4 = ["בן", "שנתו", "והוא", "שיונק"]) ∧
    (tender y n = true ↔ y = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases n <;> decide

end Talmud.TenderCalfAge
