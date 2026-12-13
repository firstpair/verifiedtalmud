import VerifiedTalmud.Catalog
/-! Niddah 16b:15–17. Compare the scope of the house-entry
example in Ben Sira with the extension given by Rabbi Yoḥanan and
the parallel maxim of Rabbi Shimon. Restrict to one’s own or another’s house. -/
namespace Talmud.UnannouncedEntry
open Catalog

def mentions (p : Person) (own sudden : Prop) :=
  sudden ∧ ((p = «ben-sira» ∧ ¬own) ∨ p = «rabbi-yochanan-b-napacha» ∨ p = «shimon-bar-yochai»)
theorem extra (o s : Prop) : mentions «rabbi-yochanan-b-napacha» o s ∧ ¬mentions «ben-sira» o s ↔ s ∧ o := by
  have : «ben-sira» ≠ «rabbi-yochanan-b-napacha» := by decide
  have : «ben-sira» ≠ «shimon-bar-yochai» := by decide
  unfold mentions
  grind
theorem same (o s : Prop) : mentions «rabbi-yochanan-b-napacha» o s ↔ mentions «shimon-bar-yochai» o s := by simp [mentions]
theorem retained (o s : Prop) (h : mentions «ben-sira» o s) : mentions «rabbi-yochanan-b-napacha» o s :=
  ⟨h.1,.inr (.inl rfl)⟩
theorem ownHome : mentions «shimon-bar-yochai» True True ∧ ¬mentions «ben-sira» True True := by
  rw [← same,extra]
  trivial

end Talmud.UnannouncedEntry
