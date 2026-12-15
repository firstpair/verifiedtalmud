import VerifiedTalmud.Catalog
/-! 117a:5. The attribution here introduces the statement at 117b paragraph 1. Count one qualifying share for departure from Egypt and one for entry into the land. Ignore inheritance transfers. The continuation treats membership in either generation symmetrically. A single share requires exactly one qualification. -/
namespace Talmud.ShimonIntroducesBothGenerations
open Catalog

def words : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר"]

abbrev shares (left entered : Bool) : Nat := (if left then 1 else 0) + (if entered then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 0).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (l e : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 5 = ["רבי", "שמעון", "בן", "אלעזר", "אומר"]) ∧
    (shares l e = 2 ↔ l = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

theorem consequence (l e : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 5 = ["רבי", "שמעון", "בן", "אלעזר", "אומר"]) ∧
    (shares l e = 1 ↔ l ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases e <;> decide

end Talmud.ShimonIntroducesBothGenerations
