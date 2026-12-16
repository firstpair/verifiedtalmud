import VerifiedTalmud.Catalog
/-! 62a:3. Represent Moses’ a fortiori argument by an explicit monotonicity assumption for this comparison. The numbers alone would not establish the exclusion. A predicate holding at one alone gives a counterexample if the comparative premise is omitted. This isolates the work of the inference. -/
namespace Talmud.TheTabletsAndThePaschalAnalogy
open Catalog

def words : List String := ["שיבר", "את", "הלוחות", "מאי", "דרש", "אמר", "ומה", "פסח", "שהוא", "אחד", "משש", "מאות", "ושלש", "עשרה", "מצות", "אמרה", "תורה", "(שמות", "יב,", "מג)", "כל", "בן", "נכר", "לא", "יאכל", "בו", "התורה", "כולה", "וישראל", "מומרים", "על", "אחת", "כמה", "וכמה"]

abbrev upward316 (excluded : Nat → Prop) := ∀ a b, a ≤ b → excluded a → excluded b

theorem textualCase (e : Nat → Prop) :
    ((words.drop 7).take 8 = ["פסח", "שהוא", "אחד", "משש", "מאות", "ושלש", "עשרה", "מצות"] ∧
     (words.drop 26).take 2 = ["התורה", "כולה"]) ∧
    (upward316 e → e 1 → e 613) := by
  refine ⟨by decide, ?_⟩
  intro h hp; exact h 1 613 (by decide) hp

theorem consequence  :
    ((words.drop 20).take 6 = ["כל", "בן", "נכר", "לא", "יאכל", "בו"] ∧
     (words.drop 30).take 4 = ["על", "אחת", "כמה", "וכמה"]) ∧
    (∃ e : Nat → Prop, e 1 ∧ ¬ e 613) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun n => n = 1, rfl, by decide⟩

end Talmud.TheTabletsAndThePaschalAnalogy
