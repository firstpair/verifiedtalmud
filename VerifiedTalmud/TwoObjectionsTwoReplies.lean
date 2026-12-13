import VerifiedTalmud.Catalog
/-! 4a:3-5. The responses attributed to Rabba and Rav Ashi are disfavored on account of separate objections. -/
namespace Talmud.TwoObjectionsTwoReplies
open Catalog

def objects (critic reply : Person) :=
  (critic = «abaye» ∧ reply = «rabbah-b-nachmani») ∨ (critic = «rav-aha-b-rava» ∧ reply = «rav-ashi»)

theorem pairings  :
    objects «abaye» «rabbah-b-nachmani» ∧ objects «rav-aha-b-rava» «rav-ashi» := by exact ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨rfl,rfl⟩⟩

theorem unique (p q r : Person) (a : objects p q) (b : objects p r) :
    q = r := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases b with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> first | rfl | contradiction

end Talmud.TwoObjectionsTwoReplies
