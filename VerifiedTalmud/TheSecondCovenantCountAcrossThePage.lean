import VerifiedTalmud.Catalog
/-! 49a:1. The preceding clause on 48b supplies three for Torah. The continuation supplies thirteen for circumcision. Only the latter clause is quoted here. Test the numerical basis of the ordering in the preceding discussion, treating the earlier three as contextual input. -/
namespace Talmud.TheSecondCovenantCountAcrossThePage
open Catalog

def words : List String := ["וזו", "נתנה", "בי\"ג", "בריתות"]

abbrev circumcision78 : Nat := 13
abbrev priorTorah78 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 4 = ["וזו", "נתנה", "בי\"ג", "בריתות"]) ∧
    (circumcision78 = priorTorah78 + 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 1).take 3 = ["נתנה", "בי\"ג", "בריתות"]) ∧
    (circumcision78 ≤ priorTorah78 + n ↔ 10 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold circumcision78 priorTorah78
  omega

end Talmud.TheSecondCovenantCountAcrossThePage
