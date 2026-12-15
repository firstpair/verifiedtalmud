import VerifiedTalmud.Catalog
/-! 47a:13. Count service including substitution. Bound the number serving by the seven sons. Compare Kimchit with the counterexamples reported by the Sages. Test sufficiency alone, leaving other causal questions open. -/
namespace Talmud.KimchitAndTheLimitsOfTheInference
open Catalog

def words : List String := ["ת\"ר", "שבעה", "בנים", "היו", "לה", "לקמחית", "וכולן", "שמשו", "בכהונה", "גדולה", "אמרו", "לה", "חכמים", "מה", "עשית", "שזכית", "לכך", "אמרה", "להם", "מימי", "לא", "ראו", "קורות", "ביתי", "קלעי", "שערי", "אמרו", "לה", "הרבה", "עשו", "כן", "ולא", "הועילו"]

abbrev remaining (sons served : Nat) := sons - served
abbrev guarantees (practice outcome : Bool) := practice = true → outcome = true

def inPassage (p : Person) : Bool :=
  if p = «kimchit» then decide ((words.drop 5).take 1 = ["לקמחית"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «kimchit» = true ∧
     (words.drop 1).take 9 = ["שבעה", "בנים", "היו", "לה", "לקמחית", "וכולן", "שמשו", "בכהונה", "גדולה"]) ∧
    (n ≤ 7 → (remaining 7 n = 0 ↔ n = 7)) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem consequence  :
    (inPassage «kimchit» = true ∧
     (words.drop 19).take 7 = ["מימי", "לא", "ראו", "קורות", "ביתי", "קלעי", "שערי"] ∧
     (words.drop 28).take 5 = ["הרבה", "עשו", "כן", "ולא", "הועילו"]) ∧
    (guarantees true true ∧ ¬ guarantees true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KimchitAndTheLimitsOfTheInference
