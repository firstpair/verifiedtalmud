import VerifiedTalmud.Catalog
/-! 22b:6–7. On ordinary days three read; the difficulty assumes the New Moon and intermediate days would then also have three. The flag is whether the day is a New Moon or intermediate Festival day. On the New Moon and the intermediate days of a Festival four read from the Torah. -/
namespace Talmud.FourReadersOnTheNewMoon
open Catalog

def paragraph6 : List String := ["ואלא", "קשיא", "זה", "הכלל", "לא", "לאתויי", "ראש", "חודש", "ומועד"]
def paragraph7 : List String := ["הא", "בהדיא", "קתני", "לה", "בראשי", "חדשים", "ומועד", "קורין", "ארבעה"]

def words : List String := paragraph6 ++ paragraph7
abbrev readers (newMoonOrFestival : Bool) : Nat := if newMoonOrFestival then 4 else 3

theorem textualCase (n : Nat) :
    ((words.drop 0).take 4 = ["ואלא", "קשיא", "זה", "הכלל"]) ∧
    (readers false + n = 3 + n) := by
  refine ⟨by decide, ?_⟩
  simp [readers]

theorem consequence (n : Nat) :
    ((words.drop 13).take 5 = ["בראשי", "חדשים", "ומועד", "קורין", "ארבעה"]) ∧
    (readers true + n = 4 + n) := by
  refine ⟨by decide, ?_⟩
  simp [readers]

end Talmud.FourReadersOnTheNewMoon
