import VerifiedTalmud.Catalog
/-! Gittin 57a:8. Bar Deroma and David utter the same verse,
but the Gemara reads David’s utterance as a question. Test whether one
classification depending only on words could recover both readings. -/
namespace Talmud.PsalmVoices
open Catalog

def verse : List String := ["הלא", "אתה", "אלהים", "זנחתנו", "ולא", "תצא", "אלהים", "בצבאותינו"]

def utterance (p : Person) (words : List String) (question : Bool) :=
  words = verse ∧ ((p = «king-david» ∧ question = true) ∨ (p = «bar-deroma» ∧ question = false))
theorem david (w : List String) (b : Bool) :
    utterance «king-david» w b ↔ w = verse ∧ b = true := by
  simp [utterance,show «king-david» ≠ «bar-deroma» by decide]
theorem contrast (w v : List String) (b c : Bool)
    (h : utterance «king-david» w b) (k : utterance «bar-deroma» v c) : w = v ∧ b ≠ c := by
  have : «king-david» ≠ «bar-deroma» := by decide
  unfold utterance at *
  grind
theorem impossible :
    ¬∃ f : List String → Bool, utterance «king-david» verse (f verse) ∧ utterance «bar-deroma» verse (f verse) := by
  rintro ⟨f,h,k⟩
  exact (contrast _ _ _ _ h k).2 rfl
theorem recover (p : Person) (b : Bool) (h : utterance p verse b) :
    p = «bar-deroma» ↔ b = false := by
  have : «king-david» ≠ «bar-deroma» := by decide
  unfold utterance at *
  grind

end Talmud.PsalmVoices
