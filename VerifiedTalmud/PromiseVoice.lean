import VerifiedTalmud.Catalog

namespace Talmud.PromiseVoice
open Catalog

/- SOURCE: Berakhot 32a:25–26.
MODELING: Compare Eleazar’s change of speaker with Samuel bar Nahmani’s appeal to Moses relaying the promise in God’s name. -/

def switching (p : Person) (firstMoses : Prop) (lastMoses : Prop) := p=«rabbi-elazar-b-pedat» ∧ firstMoses ∧ ¬lastMoses

def continuous (p : Person) (firstMoses : Prop) (lastMoses : Prop) (relay : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ firstMoses ∧ lastMoses ∧ relay

theorem attributionTest (firstMoses : Prop) (lastMoses : Prop) (relay : Prop) : switching «rabbi-elazar-b-pedat» firstMoses lastMoses ∨ continuous «rabbi-shmuel-b-nahmani» firstMoses lastMoses relay → firstMoses ∧ (lastMoses ↔ continuous «rabbi-shmuel-b-nahmani» firstMoses lastMoses relay) ∧ ¬(switching «rabbi-elazar-b-pedat» firstMoses lastMoses ∧ continuous «rabbi-shmuel-b-nahmani» firstMoses lastMoses relay) := by
  unfold switching continuous at *
  grind

theorem relayBurden (firstMoses : Prop) (lastMoses : Prop) (relay : Prop) : firstMoses → lastMoses → ¬relay → ¬continuous «rabbi-shmuel-b-nahmani» firstMoses lastMoses relay ∧ ¬switching «rabbi-elazar-b-pedat» firstMoses lastMoses := by
  unfold switching continuous at *
  grind

end Talmud.PromiseVoice
