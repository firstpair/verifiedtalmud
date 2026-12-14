import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 4:3:4. Rabbi Shimon bar Karsana distinguishes intended consumption and burning.
MODEL: Test only the stated precondition on eating in the doubtful case. Clearing this obstacle does not license burning. Flags mark intended eating, heave and tithes separated.
-/
namespace Talmud.DoubtfulTithePurposes
open Catalog

def test (v : Person) (e t h : Prop) := v=«rebbi-simeon-b-carsana» ∧ ((e → t ∧ h))

theorem criterion (t h : Prop) :
    test «rebbi-simeon-b-carsana» False t h ∧ ¬test «rebbi-simeon-b-carsana» True t h ↔ ¬t ∨ ¬h := by
  simp [test] at * <;> grind

theorem boundary (e t h : Prop) (q : ¬test «rebbi-simeon-b-carsana» e t h) :
    (test «rebbi-simeon-b-carsana» e True h ↔ h) ∧ (test «rebbi-simeon-b-carsana» e t True ↔ t) := by
  simp [test] at * <;> grind

end Talmud.DoubtfulTithePurposes
