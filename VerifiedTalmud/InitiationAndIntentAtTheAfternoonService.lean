import VerifiedTalmud.Catalog
/-! 50a:6–8. After a forced or inadvertent morning omission, the afternoon lamb requires a previously inaugurated altar. The morning flag records actual performance. On an inaugurated altar a deliberate morning omission prevents the afternoon lamb. The passage still allows afternoon incense. -/
namespace Talmud.InitiationAndIntentAtTheAfternoonService
open Catalog

def paragraph6 : List String := ["מנא", "הני", "מילי", "דת\"ר", "(שמות", "כט,", "לט)", "ואת", "הכבש", "השני", "תעשה", "בין", "הערבים", "שני", "בין", "הערבים", "ולא", "ראשון", "בין", "הערבים"]
def paragraph7 : List String := ["במד\"א", "שלא", "נתחנך", "המזבח", "אבל", "נתחנך", "המזבח", "אפילו", "ראשון", "בין", "הערבים"]
def paragraph8 : List String := ["אמר", "ר\"ש", "אימתי", "בזמן", "שהיו", "אנוסין", "או", "שוגגין", "אבל", "אם", "היו", "מזידין", "לא", "הקריבו", "כבש", "בבקר", "לא", "יקריבו", "בין", "הערבים", "לא", "הקטירו", "קטרת", "בבוקר", "יקטירו", "בין", "הערבים"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev afternoonLamb (initiated morning deliberate : Bool) := morning || (initiated && !deliberate)
abbrev incenseAfterOmission (_deliberate : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 32).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 7 = ["שני", "בין", "הערבים", "ולא", "ראשון", "בין", "הערבים"] ∧
     (words.drop 24).take 7 = ["אבל", "נתחנך", "המזבח", "אפילו", "ראשון", "בין", "הערבים"]) ∧
    (afternoonLamb i false false = i ∧ afternoonLamb i true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 39).take 4 = ["אבל", "אם", "היו", "מזידין"] ∧
     (words.drop 51).take 7 = ["לא", "הקטירו", "קטרת", "בבוקר", "יקטירו", "בין", "הערבים"]) ∧
    (afternoonLamb true false d = !d ∧ incenseAfterOmission d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.InitiationAndIntentAtTheAfternoonService
