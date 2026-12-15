import VerifiedTalmud.Catalog
/-! 99a:12. Evaluate both possible identities of the mixed son. One makes her his paternal uncle’s wife, an independent barrier. Test whether both identity assignments avoid the independent uncle’s-wife barrier. Assume the first release where required. -/
namespace Talmud.TwoGenerationsAndTheMixedSons
open Catalog

def words : List String := ["מתו", "הכשרים", "התערובות", "לבני", "הזקנה", "חולצין", "ולא", "מייבמין", "שהוא", "ספק", "אשת", "אחיו", "ואשת", "אחי", "אביו", "לבני", "הכלה", "אחד", "חולץ", "ואחד", "מייבם"]

abbrev afterRelease (older auntPossible : Bool) := !older || !auntPossible
abbrev safeForBoth (older : Bool) := afterRelease older false && afterRelease older true

theorem textualCase  :
    ((words.drop 3).take 12 = ["לבני", "הזקנה", "חולצין", "ולא", "מייבמין", "שהוא", "ספק", "אשת", "אחיו", "ואשת", "אחי", "אביו"]) ∧
    (afterRelease true false = true ∧ afterRelease true true = false ∧ safeForBoth true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    ((words.drop 15).take 6 = ["לבני", "הכלה", "אחד", "חולץ", "ואחד", "מייבם"]) ∧
    (safeForBoth o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoGenerationsAndTheMixedSons
