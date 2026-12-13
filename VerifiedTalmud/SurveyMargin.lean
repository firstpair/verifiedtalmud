import VerifiedTalmud.Catalog

namespace Talmud.SurveyMargin
open Catalog

/- SOURCE: Bava Metzia 107b:12–13.
MODELING: Track adjoining four-cubit strips separately by beneficiary under Rav Yehuda’s distinction, assuming nonoverlapping equal-length frontages. Ignore permitted imprecision in survey practice. -/

def allocation (p : Person) (channels rivers localShare common : Nat) :=
 p=«rav-yehudah-b-yechezkel» ∧ localShare=4*channels ∧ common=4*rivers

theorem swap (a b x y u v : Nat) (h : allocation «rav-yehudah-b-yechezkel» a b x y) (k : allocation «rav-yehudah-b-yechezkel» b a u v) : x+y=u+v ∧ (x=u ↔ a=b) := by
  unfold allocation at *
  grind

theorem difference (a b x y : Nat) (h : allocation «rav-yehudah-b-yechezkel» a b x y) : (x-y)/4=a-b := by
  unfold allocation at *
  grind

end Talmud.SurveyMargin
