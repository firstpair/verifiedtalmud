import VerifiedTalmud.Catalog

namespace Talmud.EveningPrayerOrder
open Catalog

/- SOURCE: Berakhot 4b:6.
MODELING: Use ordered liturgical slots. Juxtaposition here means successive blocks after evening Shema. Test the evening prayer against Joshua ben Levi’s encompassing order. -/

def adjacent (p : Person) (evening : Nat) (redemption : Nat) (prayer : Nat) := p=«rabbi-yochanan-b-napacha» ∧ evening<redemption ∧ prayer=redemption+1

def inside (p : Person) (morning : Nat) (evening : Nat) (prayer : Nat) := p=«rabbi-yehoshua-b-levi» ∧ morning<prayer ∧ prayer<evening

theorem orderObstruction (morning : Nat) (evening : Nat) (redemption : Nat) (prayer : Nat) : adjacent «rabbi-yochanan-b-napacha» evening redemption prayer → evening+2≤prayer ∧ ¬inside «rabbi-yehoshua-b-levi» morning evening prayer := by
  unfold adjacent inside at *
  grind

theorem eveningTie (morning : Nat) (evening : Nat) (redemption : Nat) (prayer : Nat) : prayer=evening → ¬adjacent «rabbi-yochanan-b-napacha» evening redemption prayer ∧ ¬inside «rabbi-yehoshua-b-levi» morning evening prayer := by
  unfold adjacent inside at *
  grind

end Talmud.EveningPrayerOrder
