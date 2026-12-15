import VerifiedTalmud.Catalog
/-! 2a:5. The first flag marks an heir, the second Rabbi Yehuda’s view. “Everyone” includes an heir. The mishna does not follow Rabbi Yehuda, for whom an heir cannot substitute. -/
namespace Talmud.EveryoneIncludesTheHeir
open Catalog

def words : List String := ["הכל", "לאיתויי", "מאי", "לאיתויי", "יורש", "ודלא", "כר'", "יהודה"]

abbrev substitutionEffective (isHeir followsYehuda : Bool) : Bool := !(isHeir && followsYehuda)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["ודלא", "כר'", "יהודה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 5 = ["הכל", "לאיתויי", "מאי", "לאיתויי", "יורש"]) ∧
    (substitutionEffective h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["ודלא", "כר'", "יהודה"]) ∧
    (substitutionEffective true y = !y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.EveryoneIncludesTheHeir
