import VerifiedTalmud.Catalog
/-! 79b:11. SOURCE juxtaposed dissents on elderly members of a household and aging trees. MODELING only the named objections to compulsory sale, not inferred votes about the other case. -/
namespace Talmud.InheritedAssets
open Catalog

inductive Asset where
  | household
  | orchard
  deriving DecidableEq

def recorded (p : Person) (a : Asset) :=
  (p = «rabban-shimon-b-gamliel-(ii)» ∧ a = .household) ∨ (p = «rabbi-yehudah-b-ilai» ∧ a = .orchard)

theorem speaker (p : Person) (a : Asset) (h : recorded p a) :
    (p = «rabbi-yehudah-b-ilai» ↔ a = .orchard) ∧ (p = «rabban-shimon-b-gamliel-(ii)» ↔ a = .household) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem unique (a : Asset) (p q : Person) (h : recorded p a) (k : recorded q a) : p = q := by
  unfold recorded at h k
  grind

theorem both : recorded «rabbi-yehudah-b-ilai» .orchard ∧ recorded «rabban-shimon-b-gamliel-(ii)» .household :=
  ⟨.inr ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩

end Talmud.InheritedAssets
