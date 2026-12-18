import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DecisiveMerit
open Catalog

/- SOURCE: Kiddushin 39b:4.
MODELING: Use Rav Yehuda’s interpretation of the balance, counting deeds in equal units. The conclusions concern tipping the balance and say nothing about when reward arrives. -/

def positive (p : Person) (merits : Nat) (faults : Nat) := p=«rav-yehudah-b-yechezkel» ∧ faults<merits

def attribution4 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "כל", "העושה", "מצוה", "אחת", "יתירה", "על", "זכיותיו", "מטיבים", "לו", "ודומה", "כמי", "שמקיים", "כל", "התורה", "כולה", "מכלל", "דהנך", "אפילו", "בחדא", "נמי", "אמר", "רב", "שמעיה", "לומר", "שאם", "היתה", "שקולה", "מכרעת"]

def participant (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((attribution4.drop 26).take 2 = ["רב", "שמעיה"]) else
  false

theorem singleTurningPoint (merits : Nat) (faults : Nat) : (participant «rav-shemaya» = true) ∧
    (¬positive «rav-yehudah-b-yechezkel» merits faults ∧ positive «rav-yehudah-b-yechezkel» (merits+1) faults ↔ merits=faults) := by
  refine ⟨by decide, ?_⟩
  unfold positive at *
  grind

theorem overcomingADeficit (merits : Nat) (faults : Nat) (extra : Nat) : (participant «rav-shemaya» = true) ∧
    (¬positive «rav-yehudah-b-yechezkel» merits faults → (positive «rav-yehudah-b-yechezkel» (merits+extra) faults ↔ faults-merits<extra)) := by
  refine ⟨by decide, ?_⟩
  unfold positive at *
  grind

end Talmud.DecisiveMerit
