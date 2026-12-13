import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 63a:26-27. The messengers distinguish Akiva’s case by the absence of peers and cite the later maturation of those left behind.
MODEL: Test absence of a peer at departure against absence at the later decision. Assume existing peers remain available.
-/
namespace Talmud.AkivaCalendarPrecedent
open Catalog

def test (v : Person) (current : Prop) (thenRank laterGain visitor : Nat) := v=«rabbi-akiva» ∧ thenRank<visitor ∧ (current → thenRank+laterGain<visitor)

theorem criterion (r g v : Nat) :
    test «rabbi-akiva» False r g v ∧ ¬test «rabbi-akiva» True r g v ↔ r<v ∧ v-r≤g := by
  simp [test] at * <;> grind

theorem boundary (r g v : Nat) (_h : test «rabbi-akiva» True r g v) (k : Nat) :
    ¬test «rabbi-akiva» True r (g+k) v ↔ v-(r+g)≤k := by
  simp [test] at * <;> grind

end Talmud.AkivaCalendarPrecedent
