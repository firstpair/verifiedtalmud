import VerifiedTalmud.Catalog

namespace Talmud.NehemyaBathing
open Catalog

/- SOURCE: Moed Katan 19b:10–11.
MODELING: The first Nehemya reports agreement with Rav Huna’s rule. The variant has a different patronymic. Isolate the special prohibition, not permission after dusk. -/

def barred (p : Person) (third : Nat) (eve : Nat) (tick : Nat) (dusk : Nat) := p=«rav-nehemya-b-rav-yehoshua» ∧ third=eve ∧ tick<dusk

theorem lastBlockedTick (third : Nat) (eve : Nat) (tick : Nat) (dusk : Nat) : barred «rav-nehemya-b-rav-yehoshua» third eve tick dusk ∧ ¬barred «rav-nehemya-b-rav-yehoshua» third eve (tick+1) dusk ↔ third=eve ∧ tick+1=dusk := by
  unfold barred at *
  grind

theorem earlierApplication (third : Nat) (eve : Nat) (tick : Nat) (dusk : Nat) : barred «rav-nehemya-b-rav-yehoshua» third eve (tick+1) dusk → barred «rav-nehemya-b-rav-yehoshua» third eve tick dusk := by
  unfold barred at *
  grind

end Talmud.NehemyaBathing
