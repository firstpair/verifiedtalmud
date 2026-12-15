import VerifiedTalmud.Catalog
/-! 43b:12. The analogy must account for recent and historical mourning. In this comparison a difference in recency alone blocks a match. Public and individual mourning also differ. The edition’s public historical and private recent examples differ on both axes. -/
namespace Talmud.RavAshiContrastsTwoKindsOfMourning
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אשי", "שאני", "אבילות", "חדשה", "מאבילות", "ישנה", "ושאני", "אבילות", "דרבים", "מאבילות", "דיחיד:"]

abbrev comparable (newA publicA newB publicB : Bool) := (newA == newB) && (publicA == publicB)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 5 = ["שאני", "אבילות", "חדשה", "מאבילות", "ישנה"]) ∧
    (comparable true p false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 5 = ["ושאני", "אבילות", "דרבים", "מאבילות", "דיחיד:"]) ∧
    (comparable n true n false = false ∧ comparable false true true false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.RavAshiContrastsTwoKindsOfMourning
