import VerifiedTalmud.Catalog
/-! 9b:8. In the discussion between Bar He He and Hillel, absence alone is insufficient. The example also requires that the companions counted the person for the undertaking. If the others all join, the expected count for this person exceeds actual participation precisely in the case singled out. An unanticipated participant can give the opposite discrepancy. -/
namespace Talmud.CountedByCompanions
open Catalog

def words : List String := ["א\"ל", "בר", "הי", "הי", "להלל", "האי", "להימנות", "להמלאות", "מיבעי", "ליה", "אלא", "זה", "שמנוהו", "חביריו", "לדבר", "מצוה", "והוא", "לא", "נמנה", "עמהן"]

def omitted (counted joined : Bool) := counted && !joined

def inPassage (p : Person) : Bool :=
  if p = «ben-he-he» then decide ((words.drop 1).take 3 = ["בר", "הי", "הי"]) else
  if p = «hillel» then decide ((words.drop 4).take 1 = ["להלל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ben-he-he» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 1).take 4 = ["בר", "הי", "הי", "להלל"] ∧
     (words.drop 12).take 8 = ["שמנוהו", "חביריו", "לדבר", "מצוה", "והוא", "לא", "נמנה", "עמהן"]) ∧
    (omitted c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c j : Bool) :
    (inPassage «ben-he-he» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 6).take 4 = ["להימנות", "להמלאות", "מיבעי", "ליה"] ∧
     (words.drop 16).take 4 = ["והוא", "לא", "נמנה", "עמהן"]) ∧
    (omitted c j = true ↔ (if j then 1 else 0 : Nat) < (if c then 1 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases j <;> decide

end Talmud.CountedByCompanions
