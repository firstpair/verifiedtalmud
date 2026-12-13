import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 5:8:6. The proposed exemption of King’s Mountain awaited Rabbi Hoshaiah but the opportunity expired before his arrival.
MODEL: Compare integer times from the proposal. A vote requires arrival before the deadline, with an optional further delay. Feasibility implies no conclusion on the vote itself.
-/
namespace Talmud.MountainVoteWindow
open Catalog

def test (v : Person) (a d t : Nat) := v=«rabbi-oshaya» ∧ (a+d<t)

theorem criterion (a d t : Nat) :
    test «rabbi-oshaya» a d t ↔ d<t-a := by
  simp [test] at * <;> grind

theorem boundary (a t : Nat) (h : t≤a) :
    (∀ d : Nat, ¬test «rabbi-oshaya» a d t) ∧ (∀ k : Nat, test «rabbi-oshaya» a 0 (t+k) ↔ a-t<k) := by
  simp [test] <;> grind

end Talmud.MountainVoteWindow
