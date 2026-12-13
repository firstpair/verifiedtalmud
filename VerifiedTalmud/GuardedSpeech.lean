import VerifiedTalmud.Catalog

namespace Talmud.GuardedSpeech
open Catalog
set_option autoImplicit false

/- Keep the homily's two walls as imagery. The actual claim is
   an implication to being counted as if one denied a principle. -/
def attribution (p : Person) (speech likeDenial : Prop) :=
  p = «rebbi-yose-b-zemina» ∧ (speech → likeDenial)

theorem exclusion (s d : Prop) (h : attribution «rebbi-yose-b-zemina» s d) (k : ¬d) :
    ¬s := fun hs => k (h.2 hs)

theorem cannot_convert :
    ∃ s d literal : Prop, attribution «rebbi-yose-b-zemina» s d ∧ d ∧ ¬s ∧ ¬literal ∧
    attribution «rebbi-yose-b-zemina» True d := by
  exact ⟨False,True,False,by simp [attribution]⟩

end Talmud.GuardedSpeech
