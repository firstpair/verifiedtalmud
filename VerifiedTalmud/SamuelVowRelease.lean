import VerifiedTalmud.Catalog
/-! 10a:9. SOURCE Samuel reads the prohibition personally. MODELING two forms of agency in the proposed inference, presupposing eligible others. -/
namespace Talmud.SamuelVowRelease
open Catalog

def reading (speaker : Person) (self others : Prop) := speaker = «shmuel-(amora)» ∧ ¬ self ∧ others

theorem notBlanket (a b : Prop) (h : reading «shmuel-(amora)» a b) : ¬ (b → a) := fun k => h.2.1 (k h.2.2)

theorem stronger (a : Prop) : (∃ b : Prop, reading «shmuel-(amora)» a b) ↔ ¬ a :=
  ⟨fun h => h.elim fun _ r => r.2.1,fun h => ⟨True,rfl,h,trivial⟩⟩

theorem missingInference : ∃ a b : Prop, ¬ a ∧ ¬ reading «shmuel-(amora)» a b := by
  exact ⟨False,False,id,fun e => e.2.2⟩

end Talmud.SamuelVowRelease
