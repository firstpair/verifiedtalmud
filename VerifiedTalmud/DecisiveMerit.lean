import VerifiedTalmud.Catalog

namespace Talmud.DecisiveMerit
open Catalog

/- SOURCE: Kiddushin 39b:4.
MODELING: Use Rav Yehuda’s interpretation of the balance, counting deeds in equal units. The conclusions concern tipping the balance and say nothing about when reward arrives. -/

def positive (p : Person) (merits : Nat) (faults : Nat) := p=«rav-yehudah-b-yechezkel» ∧ faults<merits

theorem singleTurningPoint (merits : Nat) (faults : Nat) : ¬positive «rav-yehudah-b-yechezkel» merits faults ∧ positive «rav-yehudah-b-yechezkel» (merits+1) faults ↔ merits=faults := by
  unfold positive at *
  grind

theorem overcomingADeficit (merits : Nat) (faults : Nat) (extra : Nat) : ¬positive «rav-yehudah-b-yechezkel» merits faults → (positive «rav-yehudah-b-yechezkel» (merits+extra) faults ↔ faults-merits<extra) := by
  unfold positive at *
  grind

end Talmud.DecisiveMerit
