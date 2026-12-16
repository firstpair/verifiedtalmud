import VerifiedTalmud.Catalog
/-! 1:2:8. Each example exchanges the district and the nearby city. Holding the criterion fixed must exchange the result. The two candidate rules disagree exactly when proximity and territory point to different places. The paragraph asks the question without choosing a rule. -/
namespace Talmud.TwoBorderVillagesAndTwoCriteria
open Catalog

def words : List String := ["עַיָירוֹת", "שֶׁבִּתְחוּם", "צִיפּוֹרִין", "הַסְּמוּכוֹת", "לְעַכּוֹ.", "עַיָירוֹת", "שֶׁבִּתְחוּם", "עַכּוֹ", "הַסְּמוּכוֹת", "לְצִיפּוֹרִין.", "מַה", "אַתְּ", "עֲבַד", "לוֹן.", "כְּעַכּוֹ.", "כְּצִיפּוֹרִין."]

inductive City1052 where
  | acco | sepphoris
  deriving DecidableEq
open City1052
def classify1052 (territory nearby : City1052) (byDistrict : Bool) := if byDistrict then territory else nearby

theorem textualCase (d : Bool) :
    ((words.drop 0).take 5 = ["עַיָירוֹת", "שֶׁבִּתְחוּם", "צִיפּוֹרִין", "הַסְּמוּכוֹת", "לְעַכּוֹ."] ∧
     (words.drop 5).take 5 = ["עַיָירוֹת", "שֶׁבִּתְחוּם", "עַכּוֹ", "הַסְּמוּכוֹת", "לְצִיפּוֹרִין."]) ∧
    (classify1052 sepphoris acco d ≠ classify1052 acco sepphoris d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t n : City1052) :
    ((words.drop 10).take 6 = ["מַה", "אַתְּ", "עֲבַד", "לוֹן.", "כְּעַכּוֹ.", "כְּצִיפּוֹרִין."]) ∧
    (classify1052 t n true ≠ classify1052 t n false ↔ t ≠ n) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.TwoBorderVillagesAndTwoCriteria
