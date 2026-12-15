import VerifiedTalmud.Catalog
/-! 19a:9. True indicates impurity. The alternative location in this Temple case is dung. Test both locations in the testimony. -/
namespace Talmud.TheNeedleInMeatOrDung
open Catalog

def words : List String := ["תנן", "התם", "על", "מחט", "שנמצאת", "בבשר", "שהסכין", "והידים", "טהורות", "והבשר", "טמא", "נמצאת", "בפרש", "הכל", "טהור", "אמר", "רבי", "עקיבא", "זכינו", "שאין", "טומאת", "ידים", "במקדש"]

structure State where
  knife : Bool
  hands : Bool
  meat : Bool
abbrev impurity (inMeat : Bool) : State := ⟨false, false, inMeat⟩

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 16).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 8 = ["מחט", "שנמצאת", "בבשר", "שהסכין", "והידים", "טהורות", "והבשר", "טמא"] ∧
     (words.drop 11).take 4 = ["נמצאת", "בפרש", "הכל", "טהור"]) ∧
    (((impurity m).meat = true ∧ (impurity m).knife = false ∧ (impurity m).hands = false) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 8 = ["אמר", "רבי", "עקיבא", "זכינו", "שאין", "טומאת", "ידים", "במקדש"]) ∧
    ((impurity m).hands = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheNeedleInMeatOrDung
