import VerifiedTalmud.Catalog
/-! 13b:8. Rabbi Shimon reads the equation as eligibility. A present value records an available route. Distinguish the two routes without specifying the rites. -/
namespace Talmud.EqualEligibilityDistinctAtonements
open Catalog

def words : List String := ["ולרבי", "שמעון", "הא", "ודאי", "הושוו", "מאי", "הושוו", "דבני", "כפרה", "נינהו", "מיהו", "כל", "חד", "וחד", "מכפר", "בדנפשיה"]

inductive Group where | israel | priests deriving DecidableEq
inductive Route where | communal | priestly deriving DecidableEq
abbrev way : Group → Option Route | .israel => some .communal | .priests => some .priestly

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ולרבי", "שמעון"]) else
  false

theorem textualCase (g : Group) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 5 = ["מאי", "הושוו", "דבני", "כפרה", "נינהו"]) ∧
    ((way g).isSome = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 6 = ["מיהו", "כל", "חד", "וחד", "מכפר", "בדנפשיה"]) ∧
    ((way .israel).isSome = (way .priests).isSome ∧ way .israel ≠ way .priests) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EqualEligibilityDistinctAtonements
