import VerifiedTalmud.Catalog
import VerifiedTalmud.OathOrder
/-! Shevuot 28b:12 and 29a:1. SOURCE: Abaye recovers Eifa's count when
an offering intervenes. MODEL: for a threshold of ten, compare retaining
the first nine in the count with testing the later amount independently. -/
namespace Talmud.OfferingBreak
open Catalog

def enough (separated : Bool) (later : Nat) :=
  10 ≤ (if separated then 0 else 9) + later
def recovers (speaker answer : Person) (later : Nat) :=
  speaker = «abaye» ∧ answer = «eifa» ∧ enough false later ∧ ¬enough true later

theorem interval (n : Nat) :
    recovers «abaye» «eifa» n ↔ 1 ≤ n ∧ n < 10 := by
  simp [recovers,enough]
  omega

theorem tenth : recovers «abaye» «eifa» 1 := (interval _).mpr (by decide)

theorem endpoints : ¬recovers «abaye» «eifa» 0 ∧ ¬recovers «abaye» «eifa» 10 := by
  rw [interval,interval]
  decide

theorem coexist : OathOrder.secondCounts «avimi» 10 9 ∧ recovers «abaye» «eifa» 1 :=
  ⟨OathOrder.descending.1,tenth⟩

end Talmud.OfferingBreak
