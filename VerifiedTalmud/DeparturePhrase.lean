import VerifiedTalmud.Catalog

namespace Talmud.DeparturePhrase
open Catalog

/- SOURCE: Berakhot 9a:23–24.
MODELING: Rabbi Yehoshua reads departure as the eating endpoint. Compare a candidate earlier stop without extracting a specific midnight from Rabbi Eliezer's clause. Use half-open intervals. -/

def window (p : Person) (sunset : Nat) (departure : Nat) (t : Nat) := p=«rabbi-yehoshua-b-hananyah» ∧ sunset≤t ∧ t<departure

def shorter (sunset : Nat) (t : Nat) (stop : Nat) := sunset≤t ∧ t<stop

theorem extraInterval (sunset : Nat) (departure : Nat) (t : Nat) (stop : Nat) : sunset≤stop → (window «rabbi-yehoshua-b-hananyah» sunset departure t ∧ ¬shorter sunset t stop ↔ stop≤t ∧ t<departure) := by
  unfold window shorter at *
  grind

theorem detectingTheCutoff (sunset : Nat) (departure : Nat) (stop : Nat) : sunset≤stop → stop≤departure → ((∀ n, window «rabbi-yehoshua-b-hananyah» sunset departure n ↔ shorter sunset n stop) ↔ stop=departure) := by
  unfold window shorter
  intro h1 h2
  constructor
  · intro h
    specialize h stop
    grind
  · grind

end Talmud.DeparturePhrase
