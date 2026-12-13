import VerifiedTalmud.Catalog
/-! Jerusalem Rosh Hashanah 3:6:1–2. Compare the two tests
in the cited baraita for a plugged hole, before the reformulation. Do not
apply either test to a split shofar or infer a final ruling. -/
namespace Talmud.PatchedShofar
open Catalog

def soundTest (clear : Prop) := clear
def materialTest (p : Person) (same : Prop) := p = «rabbi-natan-habavli» ∧ same
theorem disagreement (s c : Prop) : ¬(materialTest «rabbi-natan-habavli» s ↔ soundTest c) ↔
    (s ∧ ¬c) ∨ (c ∧ ¬s) := by
  simp only [materialTest,soundTest]
  grind
theorem combined (s c : Prop) :
    materialTest «rabbi-natan-habavli» s ∧ soundTest c ↔ s ∧ c := by simp [materialTest,soundTest]
theorem independent :
    (∃ s c, materialTest «rabbi-natan-habavli» s ∧ ¬soundTest c) ∧
    (∃ s c, soundTest c ∧ ¬materialTest «rabbi-natan-habavli» s) := by
  exact ⟨⟨True,False,⟨rfl,trivial⟩,id⟩,⟨False,True,trivial,fun h => h.2⟩⟩
def underZeira (p : Person) (plugged clear : Prop) := p = «rav-zera» ∧ (plugged → clear)
theorem unplugged (c : Prop) : underZeira «rav-zera» False c ∧ ¬underZeira «rav-zera» True c ↔ ¬c := by
  simp [underZeira]

end Talmud.PatchedShofar
