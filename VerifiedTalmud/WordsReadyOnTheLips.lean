import VerifiedTalmud.Catalog
/-! 99b:3. Reish Lakish criticizes studying only at intervals. Given at least one occasion of study, missing an occasion is precisely what prevents continuity in this model. The second verse supplies the ideal of keeping words ready. Study on every even occasion gives arbitrarily late returns to study while still leaving gaps. This illustrates the difference in schedules. -/
namespace Talmud.WordsReadyOnTheLips
open Catalog

def words : List String := ["(משלי", "ו,", "לב)", "ונואף", "אשה", "חסר", "לב", "אמר", "ריש", "לקיש", "זה", "הלומד", "תורה", "לפרקים", "שנאמר", "(משלי", "כב,", "יח)", "כי", "נעים", "כי", "תשמרם", "בבטנך", "יכונו", "יחדיו", "על", "שפתיך"]

abbrev intermittent827 (study : Nat → Prop) := (∃ d, study d) ∧ (∃ d, ¬ study d)
abbrev continuous827 (study : Nat → Prop) := ∀ d, study d

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (study : Nat → Prop) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 7 = ["אמר", "ריש", "לקיש", "זה", "הלומד", "תורה", "לפרקים"]) ∧
    ((∃ d, study d) → (intermittent827 study ↔ ¬ continuous827 study)) := by
  refine ⟨by decide, ?_⟩
  classical
  intro h
  constructor
  · rintro ⟨_, d, hd⟩ allDays
    exact hd (allDays d)
  · intro hn
    refine ⟨h, Classical.byContradiction ?_⟩
    intro none
    exact hn (fun d => Classical.byContradiction (fun hd => none ⟨d, hd⟩))

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 9 = ["כי", "נעים", "כי", "תשמרם", "בבטנך", "יכונו", "יחדיו", "על", "שפתיך"]) ∧
    (∃ s : Nat → Prop, (∀ n, ∃ d, n ≤ d ∧ s d) ∧ intermittent827 s) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun d => d % 2 = 0, ?_, ⟨⟨0, rfl⟩, ⟨1, by decide⟩⟩⟩
  intro n
  exact ⟨2*n, by omega, by omega⟩

end Talmud.WordsReadyOnTheLips
