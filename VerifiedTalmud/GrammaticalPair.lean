import VerifiedTalmud.Catalog
/-! 17b:7–10. Encode male by true and offspring by true. Rav Safra’s second proposal reverses the entire assignment, preserving consistency across blemish status. Abaye adds a grammatical constraint. -/
namespace Talmud.GrammaticalPair
open Catalog

abbrev Reading := Bool → Bool → Bool
def stable (f : Reading) := ∀ gender flaw, f gender flaw = f gender false
def anchors (p : Person) (f : Reading) := p = «abaye» ∧ f true false = true ∧ f false false = false
def reverseAll (p : Person) (f : Reading) := p = «rav-safra» ∧ ∀ g b, f g b = !g
theorem consistencyAlone (f : Reading) (h : reverseAll «rav-safra» f) : stable f ∧ ¬anchors «abaye» f := by
  constructor
  · intro g b; rw [h.2 g b,h.2 g false]
  · intro a; have := a.2.1; rw [h.2] at this; contradiction
theorem determines (f : Reading) (h : stable f) (a : anchors «abaye» f) : f = fun g _ => g := by
  funext g b; rw [h]; cases g
  · exact a.2.2
  · exact a.2.1
theorem partialFlip (f : Reading) (a : anchors «abaye» f) (rev : f true true = false) : ¬stable f := by
  intro h; rw [h, a.2.1] at rev; contradiction

end Talmud.GrammaticalPair
