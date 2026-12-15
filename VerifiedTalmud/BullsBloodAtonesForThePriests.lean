import VerifiedTalmud.Catalog
/-! 61a:5–6. First flag: the blood is the bull’s (else the goat’s); second: the sinners are priests. The bull’s blood atones for the priests’ impurity of the Temple. ר״ש in the baraita is taken as shimon-bar-yochai. The sacred place (Holy of Holies), the Tent of Meeting (Sanctuary) and the altar: three, each an atonement by itself. -/
namespace Talmud.BullsBloodAtonesForThePriests
open Catalog

def paragraph5 : List String := ["ר\"ש", "אומר", "כשם", "שדם", "השעיר", "הנעשה", "בפנים", "מכפר", "על", "ישראל", "בטומאת", "מקדש", "וקדשיו", "כך", "דם", "הפר", "מכפר", "על", "הכהנים", "בטומאת", "מקדש", "וקדשיו", "וכשם", "שוידוי", "של", "שעיר", "המשתלח", "מכפר", "על", "ישראל", "בשאר", "עבירות", "כך", "וידוי", "של", "פר", "מכפר", "על", "הכהנים", "בשאר", "עבירות"]
def paragraph6 : List String := ["ת\"ר", "(ויקרא", "טז,", "כ)", "וכלה", "מכפר", "את", "הקודש", "זה", "לפני", "ולפנים", "אהל", "מועד", "זה", "היכל", "מזבח", "כמשמעו", "מלמד", "שכולן", "כפרה", "כפרה", "בפני", "עצמן"]

def words : List String := paragraph5 ++ paragraph6
abbrev atones (bullsBlood priests : Bool) : Bool := bullsBlood && priests
abbrev separateAtonements : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 6 = ["כך", "דם", "הפר", "מכפר", "על", "הכהנים"]) ∧
    (atones true true = true ∧ atones b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 58).take 6 = ["מלמד", "שכולן", "כפרה", "כפרה", "בפני", "עצמן"]) ∧
    (separateAtonements = 3 ∧ (k + 1 = separateAtonements → k = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold separateAtonements
  omega

end Talmud.BullsBloodAtonesForThePriests
