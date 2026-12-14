import VerifiedTalmud.Catalog
/-! 49a:17–19. The flags mark that the morning lamb was missed and that the omission was deliberate. Plain Rabbi Shimon in the mishna is taken as Rabbi Shimon bar Yoḥai. He allows the afternoon lamb only if the omission was forced or unwitting. The flags mark that the morning incense was burned and that the golden altar is new. The number counts half-measures. A new altar is inaugurated only with incense, so the whole measure is burned in the afternoon. -/
namespace Talmud.MissedMorningLamb
open Catalog

def paragraph17 : List String := ["אמר", "ר'", "שמעון", "אימתי", "בזמן", "שהיו", "אנוסין", "או", "שוגגין", "אבל", "אם", "היו", "מזידין", "ולא", "הקריבו", "כבש", "בבוקר", "לא", "יקריבו", "בין", "הערבים"]
def paragraph18 : List String := ["לא", "הקטירו", "קטורת", "בבוקר", "יקטירו", "בין", "הערבים"]
def paragraph19 : List String := ["אמר", "רבי", "שמעון", "וכולה", "היתה", "קריבה", "בין", "הערבים", "שאין", "מחנכין", "את", "מזבח", "הזהב", "אלא", "בקטורת", "הסמים", "ולא", "מזבח", "העולה", "אלא", "בתמיד", "של", "שחר", "ולא", "את", "השולחן", "אלא", "בלחם", "הפנים", "בשבת", "ולא", "את", "המנורה", "אלא", "בשבעה", "נרותיה", "בין", "הערבים:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev bringEvening (missedMorning deliberate : Bool) : Bool := !(missedMorning && deliberate)
abbrev afternoonHalves (morningBurned newAltar : Bool) : Nat := if newAltar && !morningBurned then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["אמר", "ר'", "שמעון", "אימתי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 12 = ["אבל", "אם", "היו", "מזידין", "ולא", "הקריבו", "כבש", "בבוקר", "לא", "יקריבו", "בין", "הערבים"]) ∧
    (bringEvening true false = true ∧ bringEvening true true = false ∧ bringEvening false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 5 = ["וכולה", "היתה", "קריבה", "בין", "הערבים"]) ∧
    (afternoonHalves false true = 2 ∧ afternoonHalves true n = 1) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MissedMorningLamb
