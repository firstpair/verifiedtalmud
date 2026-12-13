import VerifiedTalmud.Catalog
import VerifiedTalmud.NeighborProtest
/-! 54b:18–19. Compare the Jerusalem neighbor explanation in Shabbat 5:4:8. The Bavli explicitly distinguishes ownership from attribution. Ability to object is a separate parameter in the Jerusalem rule. -/
namespace Talmud.AttributedCow
open Catalog

def attribution (p : Person) (owns objects : Prop) :=
  p = «rabbi-elazar-b-azaryah» ∧ ¬owns ∧ ¬objects
theorem supplement (o x a : Prop) (h : attribution «rabbi-elazar-b-azaryah» o x) :
    NeighborProtest.ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a x ↔ a := by
  simp [NeighborProtest.ground,h.2.2]
theorem overlap (o x a : Prop) :
    attribution «rabbi-elazar-b-azaryah» o x ∧ NeighborProtest.ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a x ↔ ¬o ∧ a ∧ ¬x := by
  simp [attribution,NeighborProtest.ground]; grind
theorem compatible :
    ∃ o x a : Prop, attribution «rabbi-elazar-b-azaryah» o x ∧ NeighborProtest.ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a x ∧ ¬o :=
  ⟨False,False,True,⟨rfl,id,id⟩,⟨rfl,rfl,trivial,id⟩,id⟩
theorem noConverse (a x : Prop) (h : NeighborProtest.ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a x) :
    attribution «rabbi-elazar-b-azaryah» False x ∧ ¬attribution «rabbi-elazar-b-azaryah» True x := by
  exact ⟨⟨rfl,id,h.2.2.2⟩,fun v => v.2.1 trivial⟩

end Talmud.AttributedCow
