import VerifiedTalmud.Catalog
/-! Chullin 110a:6, Menachot 29b:2. SOURCE: two different
relations between the same labels. MODEL: denotations need not
be injective. Father-in-law is assumed irreflexive. No claim that
either printed text preserves the original reading. -/
namespace Talmud.RamiReadings
open Catalog

def localText : List String := ["רמי", "בר", "תמרי", "דהוא", "רמי", "בר", "דיקולי"]
def parallelText : List String := ["ראמי", "בר", "תמרי", "דהוא", "חמוה", "דרמי", "בר", "דיקולי"]

inductive Link | alias | inLaw deriving DecidableEq

def parse : List String → Option Link
  | ["רמי","בר","תמרי","דהוא","רמי","בר","דיקולי"] => some .alias
  | ["ראמי","בר","תמרי","דהוא","חמוה","דרמי","בר","דיקולי"] => some .inLaw
  | _ => none

def fits {α : Type} (f : Person → α) (parent : α → α → Prop)
    (a b : Person) (words : List String) :=
  (parse words=some .alias ∧ f a=f b) ∨ (parse words=some .inLaw ∧ parent (f a) (f b))

theorem labels : parse localText=some .alias ∧ parse parallelText=some .inLaw := by decide

theorem localReading {α : Type} (f : Person → α) (rel : α → α → Prop) :
    fits f rel «rami-b-tamrei» «rami-bar-dikkulei» localText ↔ f «rami-b-tamrei»=f «rami-bar-dikkulei» := by
  simp [fits,labels.1]

theorem parallelReading {α : Type} (f : Person → α) (rel : α → α → Prop) :
    fits f rel «rami-b-tamrei» «rami-bar-dikkulei» parallelText ↔ rel (f «rami-b-tamrei») (f «rami-bar-dikkulei») := by
  simp [fits,labels.2]

theorem impossible {α : Type} (f : Person → α) (rel : α → α → Prop)
    (irr : ∀ x, ¬ rel x x) :
    ¬ (fits f rel «rami-b-tamrei» «rami-bar-dikkulei» localText ∧ fits f rel «rami-b-tamrei» «rami-bar-dikkulei» parallelText) := by
  rw [localReading,parallelReading]
  rintro ⟨h,k⟩
  rw [h] at k
  exact irr _ k

theorem change {α : Type} (f g : Person → α) (rel : α → α → Prop)
    (irr : ∀ x, ¬ rel x x) (h : fits f rel «rami-b-tamrei» «rami-bar-dikkulei» localText)
    (k : fits g rel «rami-b-tamrei» «rami-bar-dikkulei» parallelText) :
    f «rami-b-tamrei» ≠ g «rami-b-tamrei» ∨ f «rami-bar-dikkulei» ≠ g «rami-bar-dikkulei» := by
  rw [localReading] at h
  rw [parallelReading] at k
  by_cases eq : f «rami-b-tamrei» = g «rami-b-tamrei»
  · right
    intro e
    rw [←eq,←e,h] at k
    exact irr _ k
  · exact Or.inl eq

theorem consistent :
    ∃ f g : Person → Bool, fits f (· ≠ ·) «rami-b-tamrei» «rami-bar-dikkulei» localText ∧
      fits g (· ≠ ·) «rami-b-tamrei» «rami-bar-dikkulei» parallelText ∧ f «rami-b-tamrei»=g «rami-b-tamrei» := by
  refine ⟨fun _ => true, fun p => decide (p=«rami-b-tamrei»),?_⟩
  rw [localReading,parallelReading]
  decide

end Talmud.RamiReadings
