import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Beitzah 14a:3–6. DISPUTE: Rav Huna and Rav Hisda,
without allocation. MODEL: advance knowledge that the ingredient
will be needed, and retention of flavor. Keep both permutations. -/
namespace Talmud.SeasoningReasons
open Catalog

def requireChange (speaker : Person) (hunaKnowledge known stable : Bool) :=
  if speaker = «rav-huna» then (if hunaKnowledge then known else stable)
  else if speaker = «rav-chisda» then (if hunaKnowledge then stable else known)
  else false

def attribution4 : List String := ["גמ׳", "דכולי", "עלמא", "מיהת", "מלח", "בעיא", "שנוי", "מ\"ט", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "כל", "הקדרות", "כולן", "צריכות", "מלח", "ואין", "כל", "הקדרות", "צריכות", "תבלין"]

def participant (p : Person) : Bool :=
  if p = «rav-huna» then decide ((attribution4.drop 8).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((attribution4.drop 10).take 2 = ["ורב", "חסדא"]) else
  false

theorem swapped (p k s : Bool) :
    requireChange «rav-huna» p k s = requireChange «rav-chisda» (!p) k s := by
  cases p <;> simp +decide [requireChange]

theorem distinct (p k s : Bool) :
    requireChange «rav-huna» p k s ≠ requireChange «rav-chisda» p k s ↔ k ≠ s := by
  cases p <;> simp +decide [requireChange,ne_comm]

theorem salt (p : Bool) :
    requireChange «rav-huna» p true true = true ∧ requireChange «rav-chisda» p true true = true := by
  cases p <;> decide

theorem robust (k s : Bool) :
    (participant «rav-huna» = true ∧
     participant «rav-chisda» = true) ∧
    ((∀ p, requireChange «rav-chisda» p k s = true) ↔ k=true ∧ s=true) := by
  refine ⟨by decide, ?_⟩
  simp +decide [Bool.forall_bool,requireChange]

theorem knownFresh (p : Bool) :
    (participant «rav-huna» = true ∧
     participant «rav-chisda» = true) ∧
    (requireChange «rav-huna» p true false = true ↔ p=true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem saffron (p : Bool) :
    requireChange «rav-huna» p false true = requireChange «rav-chisda» p true false ∧
    requireChange «rav-chisda» p false true = requireChange «rav-huna» p true false := by
  cases p <;> decide

theorem identify (p q k s : Bool) :
    (participant «rav-huna» = true ∧
     participant «rav-chisda» = true) ∧
    (requireChange «rav-huna» p k s = requireChange «rav-huna» q k s ↔ p=q ∨ k=s) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> simp [requireChange,eq_comm]

end Talmud.SeasoningReasons
