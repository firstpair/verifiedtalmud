import VerifiedTalmud.Catalog
/-! 39b:16. There were two cubit rods, one at each corner: two in all. The first flag marks the two cubits of Kelim, the second the measure discussed here: he applies it to the former, not the latter. -/
namespace Talmud.TwoCubitsInTheTemple
open Catalog

def words : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "לשתי", "אמות", "דתנן", "שתי", "אמות", "היו"]

abbrev rods (northeast southeast : Nat) : Nat := northeast + southeast
abbrev refersTo (twoCubits bekhorotMeasure : Bool) : Bool := twoCubits && !bekhorotMeasure

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 0).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 8).take 4 = ["דתנן", "שתי", "אמות", "היו"]) ∧
    (rods 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t b : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 2 = ["לשתי", "אמות"]) ∧
    (refersTo t b = true ↔ t = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.TwoCubitsInTheTemple
