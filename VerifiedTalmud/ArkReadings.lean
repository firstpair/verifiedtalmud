import VerifiedTalmud.Catalog
/-! 35a:17–20. Preserve the unresolved pairing of two interpretations. The later named claims about Uzzah and David are separate from the earlier exchange. -/
namespace Talmud.ArkReadings
open Catalog

def accounts (p q : Person) := p = «rabbi-yochanan-b-napacha» ∧ q = «rabbi-elazar-b-pedat» ∨ p = «rabbi-elazar-b-pedat» ∧ q = «rabbi-yochanan-b-napacha»
def later (speaker subject : Person) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ subject = «uzzah» ∨ speaker = «rabbi-elazar-b-pedat» ∧ subject = «king-david»
theorem invariant (p q : Person) (h : accounts p q) : accounts q p ∧ p ≠ q := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold accounts <;> decide
theorem separate : ∀ p q, accounts p q → accounts q p ∧ later «rabbi-yochanan-b-napacha» «uzzah» ∧ later «rabbi-elazar-b-pedat» «king-david» :=
  fun p q h => ⟨(invariant p q h).1, .inl ⟨rfl,rfl⟩, .inr ⟨rfl,rfl⟩⟩
theorem bothWays : ∃ p q, accounts p q ∧ later p «uzzah» ∧
    ∃ a b, accounts a b ∧ later b «uzzah» ∧ p ≠ a :=
  ⟨«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»,.inr ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,by decide⟩

end Talmud.ArkReadings
