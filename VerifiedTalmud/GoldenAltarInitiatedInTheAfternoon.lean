import VerifiedTalmud.Catalog
/-! 50a:11–13. The first flag marks the afternoon incense, the second the morning incense. Rabbi Shimon says only the afternoon incense initiates it; ר"ש in the mishna is taken to be Rabbi Shimon bar Yoḥai. The first flag marks that the lamps were lit in the evening, the second that they are cleaned in the morning. Cleaning in the morning presupposes lighting the evening before, so the service begins in the afternoon. -/
namespace Talmud.GoldenAltarInitiatedInTheAfternoon
open Catalog

def paragraph11 : List String := ["אמר", "ר\"ש", "וכולה", "היתה", "קריבה", "בין", "הערבים", "שאין", "מחנכין", "את", "מזבח", "הזהב", "אלא", "בקטרת", "הסמים", "של", "בין", "הערבים", "וכו':", "והתניא", "בקטרת", "הסמים", "של", "שחר", "תנאי", "היא"]
def paragraph12 : List String := ["אמר", "אביי", "מסתברא", "כמ\"ד", "בקטרת", "הסמים", "של", "בין", "הערבים", "דכתיב", "(שמות", "ל,", "ז)", "בבקר", "בבקר", "בהיטיבו", "את", "הנרות", "יקטירנה"]
def paragraph13 : List String := ["אי", "לאו", "דעבד", "הדלקה", "מאורתא", "הטבה", "בצפרא", "מהיכא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev initiatesAltar (afternoonIncense morningIncense : Bool) : Bool := afternoonIncense
abbrev cleaningAfterLighting (litInEvening cleanedInMorning : Bool) : Bool := !cleanedInMorning || litInEvening

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["אמר", "ר\"ש", "וכולה"]) else
  if p = «abaye» then decide ((words.drop 26).take 3 = ["אמר", "אביי", "מסתברא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 11 = ["שאין", "מחנכין", "את", "מזבח", "הזהב", "אלא", "בקטרת", "הסמים", "של", "בין", "הערבים"]) ∧
    (initiatesAltar true m = true ∧ initiatesAltar false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 8 = ["אי", "לאו", "דעבד", "הדלקה", "מאורתא", "הטבה", "בצפרא", "מהיכא"]) ∧
    (cleaningAfterLighting l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GoldenAltarInitiatedInTheAfternoon
