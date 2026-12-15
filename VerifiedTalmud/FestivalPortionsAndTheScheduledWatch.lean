import VerifiedTalmud.Catalog
/-! 55b:13–15. Designated means mandated for the festival itself. Hold fixed a portion available to priests. Scheduled duties remain separate. Use Rav Hisda’s interpretation and vary the occasion and designation independently. -/
namespace Talmud.FestivalPortionsAndTheScheduledWatch
open Catalog

def paragraph13 : List String := ["בעצרת", "אומר", "לו", "הילך", "מצה", "הילך", "חמץ", "משמר", "שזמנו", "קבוע", "הוא", "מקריב", "תמידין", "נדרים", "ונדבות", "ושאר", "קרבנות", "צבור", "ומקריב", "את", "הכל:"]
def paragraph14 : List String := ["גמ׳", "אימורי", "הרגלים", "של", "גבוה", "נינהו", "אמר", "רב", "חסדא", "מה", "שאמור", "ברגלים"]
def paragraph15 : List String := ["ת\"ר", "מנין", "שכל", "המשמרות", "שוות", "באימורי", "הרגלים", "ת\"ל", "(דברים", "יח,", "ו)", "ובא", "בכל", "אות", "נפשו", "ושרת", "יכול", "אף", "בשאר", "ימות", "השנה", "כן", "תלמוד", "לומר", "מאחד", "שעריך", "לא", "אמרתי", "אלא", "בשעה", "שכל", "ישראל", "נכנסין", "בשער", "אחד:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev equalSharing (festival designated altar : Bool) := festival && designated && !altar

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 28).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 8 = ["משמר", "שזמנו", "קבוע", "הוא", "מקריב", "תמידין", "נדרים", "ונדבות"] ∧
     (words.drop 27).take 6 = ["אמר", "רב", "חסדא", "מה", "שאמור", "ברגלים"]) ∧
    (equalSharing true d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 22).take 5 = ["אימורי", "הרגלים", "של", "גבוה", "נינהו"] ∧
     (words.drop 35).take 5 = ["שכל", "המשמרות", "שוות", "באימורי", "הרגלים"] ∧
     (words.drop 59).take 9 = ["לא", "אמרתי", "אלא", "בשעה", "שכל", "ישראל", "נכנסין", "בשער", "אחד:"]) ∧
    (equalSharing f d true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.FestivalPortionsAndTheScheduledWatch
