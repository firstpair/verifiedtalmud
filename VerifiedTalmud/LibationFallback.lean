import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 73b:12. Rabbi Shimon reports common supply when a gentile abroad sends an offering without libations.
MODEL: Aggregate equal units, each sent complete or omitted. No partial deliveries.
-/
namespace Talmud.LibationFallback
open Catalog

def test (v : Person) (sent common total : Nat) := v=«shimon-bar-yochai» ∧ sent+common=total

theorem transfer (s p t k : Nat) (h : test «shimon-bar-yochai» s p t) :
    test «shimon-bar-yochai» (s+k) (p-k) t ↔ k≤p := by
  simp [test] at * <;> omega

theorem compare (s p t a b : Nat) (h : test «shimon-bar-yochai» s p t) (k : test «shimon-bar-yochai» a b t) :
    s<a ↔ b<p := by
  simp [test] at * <;> omega

end Talmud.LibationFallback
