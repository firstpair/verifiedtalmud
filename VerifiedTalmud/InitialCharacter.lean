import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 29a:7. Abaye and Rava disagree over Yoḥanan's initial character. Compare :4–8.
MODEL: Use the common proposition about initial righteousness, without deciding whether Abaye's identification is literal. Test a universal implication on a named counterinstance.
-/
namespace Talmud.InitialCharacter
open Catalog

def initial (reader subject : Person) :=
  reader = «rava» ∧ subject=«yochanan-the-high-priest»

def stable (reader : Person) (changed : Person → Prop) :=
  ∀ p, initial reader p → ¬changed p

theorem disagreement (changed : Person → Prop) :
    stable «abaye» changed ∧ ¬stable «rava» changed ↔ changed «yochanan-the-high-priest» := by
  simp [stable,initial, «abaye», «rava»]

theorem noYannaiSubstitution :
    ∃ c, c «yannai» ∧ stable «rava» c ∧ ¬c «yochanan-the-high-priest» := by
  refine ⟨fun p => p=«yannai»,rfl,?_,by decide⟩
  simp [stable, initial, «yochanan-the-high-priest», «yannai»]

end Talmud.InitialCharacter
