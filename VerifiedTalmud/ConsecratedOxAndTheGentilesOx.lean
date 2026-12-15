import VerifiedTalmud.Catalog
/-! 37b:11–12. Owners: 0 a Jew, 1 the Temple, 2 a gentile. “The ox of his fellow” excludes a consecrated ox in either direction; the Jew–Jew line (half damage for innocuous) is the baseline. A Jew’s ox that gored a gentile’s is exempt; a gentile’s that gored a Jew’s pays full damages whether innocuous or forewarned. -/
namespace Talmud.ConsecratedOxAndTheGentilesOx
open Catalog

def paragraph11 : List String := ["מתני׳", "שור", "של", "ישראל", "שנגח", "שור", "של", "הקדש", "ושל", "הקדש", "שנגח", "לשור", "של", "הדיוט", "פטור", "שנאמר", "(שמות", "כא,", "לה)", "שור", "רעהו", "ולא", "שור", "של", "הקדש"]
def paragraph12 : List String := ["שור", "של", "ישראל", "שנגח", "לשור", "של", "כנעני", "פטור", "ושל", "כנעני", "שנגח", "לשור", "של", "ישראל", "בין", "תם", "בין", "מועד", "משלם", "נזק", "שלם:"]

def words : List String := paragraph11 ++ paragraph12
abbrev pays (attackerOwner victimOwner : Nat) (damage : Nat) : Nat := if attackerOwner = 2 ∧ victimOwner = 0 then damage else if victimOwner = 0 ∧ attackerOwner = 0 then damage / 2 else 0

theorem textualCase  :
    ((words.drop 19).take 6 = ["שור", "רעהו", "ולא", "שור", "של", "הקדש"]) ∧
    (pays 0 1 100 = 0 ∧ pays 1 0 100 = 0 ∧ pays 0 0 100 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 7 = ["בין", "תם", "בין", "מועד", "משלם", "נזק", "שלם:"]) ∧
    (pays 0 2 100 = 0 ∧ pays 2 0 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedOxAndTheGentilesOx
