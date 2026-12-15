import VerifiedTalmud.Catalog
/-! 56a:19–21. Back to when the alley was checked or swept; for the first tanna moist or dry makes no difference. The flag says it is dry. Rabbi Shimon (bar Yoḥai, in the mishna): only a dry one defiles back to the check; a moist one only to when it could still be moist. -/
namespace Talmud.DryAndMoistCreepingAnimalRetroactively
open Catalog

def paragraph19 : List String := ["מתני׳", "השרץ", "שנמצא", "במבוי", "מטמא", "למפרע", "עד", "שיאמר", "בדקתי", "את", "המבוי", "הזה", "ולא", "היה", "בו", "שרץ", "או", "עד", "שעת", "כבוד"]
def paragraph20 : List String := ["וכן", "כתם", "שנמצא", "בחלוק", "מטמא", "למפרע", "עד", "שיאמר", "בדקתי", "את", "החלוק", "הזה", "ולא", "היה", "בו", "כתם", "או", "עד", "שעת", "הכבוס"]
def paragraph21 : List String := ["ומטמא", "בין", "לח", "בין", "יבש", "ר\"ש", "אומר", "היבש", "מטמא", "למפרע", "והלח", "אינו", "מטמא", "אלא", "עד", "שעת", "שיהא", "יכול", "לחזור", "ולהיות", "לח"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev retroactive (p : Person) (dry : Bool) : Bool := if p = «shimon-bar-yochai» then dry else true
abbrev firstTannaRetro (dry : Bool) : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 45).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 5 = ["השרץ", "שנמצא", "במבוי", "מטמא", "למפרע"]) ∧
    (firstTannaRetro a = true ∧ retroactive «shimon-bar-yochai» true = firstTannaRetro true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 8 = ["ר\"ש", "אומר", "היבש", "מטמא", "למפרע", "והלח", "אינו", "מטמא"]) ∧
    (retroactive «shimon-bar-yochai» false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DryAndMoistCreepingAnimalRetroactively
