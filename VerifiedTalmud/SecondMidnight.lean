import VerifiedTalmud.Catalog

namespace Talmud.SecondMidnight
open Catalog

/- SOURCE: Zevachim 87a:3.
MODELING: For separation before midnight and return after dawn, Rabbah counts consumption at the next midnight while Ḥisda never does. Model the dispute only for the stipulated history and its second midnight. -/

def secondMidnight (p : Person) (time : Nat) (midnight : Nat) (claimed : Prop) :=
 (p=«rabbah-b-nachmani» ∧ (claimed ↔ midnight≤time)) ∨ (p=«rav-chisda» ∧ (¬claimed))

theorem contrast (time : Nat) (midnight : Nat) (claimed : Prop) : ¬(secondMidnight «rabbah-b-nachmani» time midnight claimed ↔ secondMidnight «rav-chisda» time midnight claimed) ↔ midnight≤time := by
  have ne : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  unfold secondMidnight; grind

theorem intersection (time : Nat) (midnight : Nat) (claimed : Prop) : secondMidnight «rabbah-b-nachmani» time midnight claimed ∧ secondMidnight «rav-chisda» time midnight claimed ↔ time<midnight ∧ ¬claimed := by
  have ne : «rabbah-b-nachmani» ≠ «rav-chisda» := by decide
  unfold secondMidnight; grind

end Talmud.SecondMidnight
