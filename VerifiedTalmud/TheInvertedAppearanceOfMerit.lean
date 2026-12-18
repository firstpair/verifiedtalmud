import VerifiedTalmud.Catalog
/-! 39b:5. Model the objection from the baraita. Starting from balance, one extra merit places a person on the suffering side of its description of this world. Treat the two appearances as described in the objection, leaving ultimate reward outside the comparison. -/
namespace Talmud.TheInvertedAppearanceOfMerit
open Catalog

def words : List String := ["וכל", "העושה", "מצוה", "אחת", "יתירה", "על", "זכיותיו", "מטיבין", "לו", "ורמינהו", "כל", "שזכיותיו", "מרובין", "מעונותיו", "מריעין", "לו", "ודומה", "כמי", "ששרף", "כל", "התורה", "כולה", "ולא", "שייר", "ממנה", "אפילו", "אות", "אחת", "וכל", "שעונותיו", "מרובין", "מזכיותיו", "מטיבין", "לו", "ודומה", "כמי", "שקיים", "כל", "התורה", "כולה", "ולא", "חיסר", "אות", "אחת", "ממנה"]

abbrev apparentGood1577 (merits sins : Nat) := merits < sins
abbrev apparentHarm1577 (merits sins : Nat) := sins < merits

theorem textualCase (n : Nat) :
    ((words.drop 10).take 6 = ["כל", "שזכיותיו", "מרובין", "מעונותיו", "מריעין", "לו"]) ∧
    (apparentHarm1577 (n+1) n ∧ ¬ apparentGood1577 (n+1) n) := by
  refine ⟨by decide, ?_⟩
  unfold apparentHarm1577 apparentGood1577
  omega

theorem consequence (m s : Nat) :
    ((words.drop 28).take 6 = ["וכל", "שעונותיו", "מרובין", "מזכיותיו", "מטיבין", "לו"]) ∧
    ((¬ apparentGood1577 m s ∧ ¬ apparentHarm1577 m s) ↔ m = s) := by
  refine ⟨by decide, ?_⟩
  unfold apparentGood1577 apparentHarm1577
  omega

end Talmud.TheInvertedAppearanceOfMerit
