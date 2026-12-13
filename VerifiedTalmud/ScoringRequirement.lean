import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 32b:3. Minyumi bar Hilkiya transmits Rav's requirement through Hama bar Gurya. Compare the contrary baraita in 32b:4 and the distinction in 32b:5.
MODEL: Test scoring independently of copying and permission to reduce sanctity. The first spelling מניומי suffices for the link.
-/
namespace Talmud.ScoringRequirement
open Catalog

def scoring (report : Person) (lined : Prop) :=
  report = «rav-minyomi-b-hilkiya» ∧ lined

def reuse (report : Person) (lowering lined : Prop) :=
  lowering ∧ scoring report lined

theorem permissionAlone (l : Prop) :
    (∃ p, reuse «rav-minyomi-b-hilkiya» p l) ↔ l := by
  constructor
  · rintro ⟨p,h⟩
    exact h.2.2
  · exact fun h => ⟨True,trivial,rfl,h⟩

theorem distinction (p l : Prop) :
    (p ∧ ¬ reuse «rav-minyomi-b-hilkiya» p l) ↔ p ∧ ¬ l := by
  simp [reuse,scoring]
  grind

def conclusion (mezuzah scored : Prop) := mezuzah → scored

theorem mismatch (l : Prop) :
    (conclusion False l ∧ ¬ scoring «rav-minyomi-b-hilkiya» l) ↔ ¬l := by
  simp [scoring,conclusion]

end Talmud.ScoringRequirement
