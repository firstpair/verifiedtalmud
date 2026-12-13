import VerifiedTalmud.Catalog

namespace Talmud.SeaPrecedence
open Catalog

/- SOURCE: Sotah 37a:1–3.
MODELING: Benjamin is the tribe named for the biblical son of Jacob, distinct from the Bava Batra steward. Compare entry priority of Benjamin’s tribe and Nahshon leading Judah. Assume one comparison clock and strict priority for the reported first entry. -/

def first (speaker entrant : Person) (b n : Nat) :=
  (speaker=«rabbi-meir» ∧ entrant=«benjamin» ∧ b<n) ∨
  (speaker=«rabbi-yehudah-b-ilai» ∧ entrant=«nachshon-ben-aminadav» ∧ n<b)

theorem incompatible (b n : Nat) :
    ¬(first «rabbi-meir» «benjamin» b n ∧
      first «rabbi-yehudah-b-ilai» «nachshon-ben-aminadav» b n) := by
  have e : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold first
  grind

theorem exhaustive (b n : Nat) :
    (first «rabbi-meir» «benjamin» b n ∨
     first «rabbi-yehudah-b-ilai» «nachshon-ben-aminadav» b n) ↔ b≠n := by
  unfold first
  grind

theorem shift (p e : Person) (b n k : Nat) :
    first p e (b+k) (n+k) ↔ first p e b n := by
  simp [first]

end Talmud.SeaPrecedence
