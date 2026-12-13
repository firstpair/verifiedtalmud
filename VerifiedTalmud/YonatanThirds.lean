import VerifiedTalmud.Catalog

namespace Talmud.YonatanThirds
open Catalog

/- SOURCE: Bava Batra 133b:12.
MODELING: Read Yonatan ben Uzziel’s thirds as equal integral shares of an exhausted estate. -/

def division (p : Person) (total : Nat) (sold : Nat) (dedicated : Nat) (returned : Nat) := p=«rabbi-yonatan-b-uziel» ∧ total=sold+dedicated+returned ∧ sold=dedicated ∧ dedicated=returned

theorem outsideChildren (total : Nat) (sold : Nat) (dedicated : Nat) (returned : Nat) : division «rabbi-yonatan-b-uziel» total sold dedicated returned → sold+dedicated=2*returned := by
  unfold division at *
  grind

theorem undividedRemainder (total : Nat) (sold : Nat) (dedicated : Nat) (returned : Nat) : ¬division «rabbi-yonatan-b-uziel» (3*total+1) sold dedicated returned := by
  unfold division at *
  grind

end Talmud.YonatanThirds
