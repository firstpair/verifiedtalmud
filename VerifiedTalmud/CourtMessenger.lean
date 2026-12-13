import VerifiedTalmud.Catalog
/-! 16a:3. Two prooftexts used by Rava: sending for Dathan and Abiram, and direct summons to Korah. Distinguish procedural features. -/
namespace Talmud.CourtMessenger
open Catalog

def evidence (reader actor : Person) (sent : Prop) (verse : Nat) :=
  reader = «rava» ∧ actor = «moses» ∧ ((sent ∧ verse = 12) ∨ (¬ sent ∧ verse = 16))

theorem distinction (s : Prop) (v : Nat) (h : evidence «rava» «moses» s v) :
    (s ↔ v = 12) ∧ (¬ s ↔ v = 16) := by
  unfold evidence at h
  grind

theorem both (v w : Nat) (h : evidence «rava» «moses» True v) (k : evidence «rava» «moses» False w) :
    w = v + 4 := by
  simp [evidence] at h k
  omega

end Talmud.CourtMessenger
