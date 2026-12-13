import VerifiedTalmud.Catalog

namespace Talmud.InheritanceProxy
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 8:3:1–2.
MODELING: Lakish transmits the comparison between ordinary and double portions. Track the father’s share represented by his son in the grandfather’s estate. Ignore any later division among the father’s heirs. Firstborn status below belongs to the father. -/

def branch (p : Person) (first : Bool) (share : Nat) :=
  if p=«rabbi-shimon-b-lakish» ∧ first=true then 2*share else share

theorem premium (u : Nat) : branch «rabbi-shimon-b-lakish» true u - branch «rabbi-shimon-b-lakish» false u = u := by
  simp [branch]; omega

theorem estate (n u : Nat) : branch «rabbi-shimon-b-lakish» true u + n * branch «rabbi-shimon-b-lakish» false u = (n+2)*u := by
  simp [branch,Nat.add_mul,Nat.add_comm]

end Talmud.InheritanceProxy
