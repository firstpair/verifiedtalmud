import VerifiedTalmud.Catalog

namespace Talmud.MajorityParity
open Catalog

/- SOURCE: Yevamot 14a:3–4.
MODELING: Before the heavenly voice, distinguish numerical majority from a majority binding only among intellectual peers. These are school counts. -/

def raw (hillelCount : Nat) (shammaiCount : Nat) := shammaiCount<hillelCount

def qualified (hillelCount : Nat) (shammaiCount : Nat) (parity : Prop) := parity ∧ 2*hillelCount>hillelCount+shammaiCount

theorem separateTests (hillelCount : Nat) (shammaiCount : Nat) (parity : Prop) : raw hillelCount shammaiCount ∧ ¬qualified hillelCount shammaiCount parity ↔ shammaiCount<hillelCount ∧ ¬parity := by
  unfold raw qualified at *
  grind

theorem voteGrowth (hillelCount : Nat) (shammaiCount : Nat) (extra : Nat) (parity : Prop) : ¬parity → ¬qualified (hillelCount+extra) shammaiCount parity := by
  unfold qualified at *
  grind

end Talmud.MajorityParity
