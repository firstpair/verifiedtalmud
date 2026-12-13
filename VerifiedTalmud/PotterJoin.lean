import VerifiedTalmud.Catalog

namespace Talmud.PotterJoin
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 2:4:1–3.
MODELING: For the described lamp and wick arrangements, distinguish a unit formed by the potter from a connection through moisture. Model Judah’s liquid-connection argument as an additional sufficient ground. Avoid deciding the separate question of later plastering. -/

def connected (p : Option Person) (formed moisture : Prop) :=
  formed ∨ (p=some «rabbi-yehudah-b-ilai» ∧ moisture)

theorem split (f m : Prop) :
    (connected (some «rabbi-yehudah-b-ilai») f m ∧ ¬connected none f m) ↔ ¬f ∧ m := by
  unfold connected
  grind

theorem stable (f : Prop) :
    (∀ m, connected (some «rabbi-yehudah-b-ilai») f m) ↔ f := by
  constructor
  · intro h
    simpa [connected] using h False
  · intro h m
    exact Or.inl h

theorem twoArrangements (f g : Prop) :
    (∀ m, connected (some «rabbi-yehudah-b-ilai») f m ↔
      connected (some «rabbi-yehudah-b-ilai») g m) ↔ (f ↔ g) := by
  constructor
  · intro h
    simpa [connected] using h False
  · unfold connected
    grind

end Talmud.PotterJoin
