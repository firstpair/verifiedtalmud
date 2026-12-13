import VerifiedTalmud.Catalog

namespace Talmud.YavneRequest
open Catalog

/- SOURCE: Gittin 56b:5–6.
MODELING: Interpret Yohanan ben Zakkai’s concern about asking too much of Vespasian as a hypothetical acceptance ceiling. Use positive ordered request sizes, not historical estimates or guarantees. -/

def outcome (requester recipient : Person) (ask cap : Nat) := if requester=«rabban-yochanan-b-zakkai» ∧ recipient=«aspasyanos» ∧ ask≤cap then ask else 0

theorem gap (a b c : Nat) (h : 0<a) (k : a<b) : outcome «rabban-yochanan-b-zakkai» «aspasyanos» a c > outcome «rabban-yochanan-b-zakkai» «aspasyanos» b c ↔ a≤c ∧ c<b := by
  simp [outcome]; split <;> split <;> omega

theorem both (a b c : Nat) (h : a<b) (k : b≤c) : outcome «rabban-yochanan-b-zakkai» «aspasyanos» a c < outcome «rabban-yochanan-b-zakkai» «aspasyanos» b c := by
  simp [outcome,k,Nat.le_trans (Nat.le_of_lt h) k,h]

end Talmud.YavneRequest
