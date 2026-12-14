import VerifiedTalmud.Catalog
/-! 109b:4–6. Rabbi Yoḥanan says such a claim is believed, so Abaye told the man to give at least one furrow. The flags mark the furrow claim and a claim of buying it back. The father could have claimed he bought it back, which Rabbi Yoḥanan also believes, so the orphans kept the row; Abaye praised such a guardian. -/
namespace Talmud.GuardianArguesForOrphans
open Catalog

def paragraph4 : List String := ["ההוא", "דעשאה", "סימן", "לאחר", "ערער", "ושכיב", "ואוקים", "אפוטרופא", "אתא", "אפוטרופוס", "לקמיה", "דאביי", "א\"ל", "עשאה", "סימן", "לאחר", "איבד", "את", "זכותו"]
def paragraph5 : List String := ["אמר", "אי", "הוה", "אבוהון", "דיתמי", "קיים", "הוה", "טעין", "ואמר", "תלם", "אחד", "עשיתי", "לך", "א\"ל", "שפיר", "קאמרת", "דאמר", "ר'", "יוחנן", "אם", "טען", "ואמר", "תלם", "אחד", "עשיתי", "לך", "נאמן", "זיל", "הב", "ליה", "מיהת", "תלם", "אחד"]
def paragraph6 : List String := ["הוה", "עלה", "ריכבא", "דדיקלי", "אמר", "ליה", "אי", "הוה", "אבוהון", "דיתמי", "קיים", "הוה", "טעין", "ואמר", "חזרתי", "ולקחתי", "ממנו", "א\"ל", "שפיר", "קאמרת", "דא\"ר", "יוחנן", "אם", "טען", "ואמר", "חזרתי", "ולקחתיו", "ממנו", "נאמן", "אמר", "אביי", "האי", "מאן", "דמוקים", "אפוטרופא", "נוקים", "כי", "האי", "דידע", "לאפוכי", "בזכותא", "דיתמי:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev guardianGets (furrowClaim boughtBack : Bool) : String := if boughtBack then "row of palms" else if furrowClaim then "one furrow" else "nothing"

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 11).take 1 = ["דאביי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 3 = ["דאמר", "ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 46).take 6 = ["זיל", "הב", "ליה", "מיהת", "תלם", "אחד"]) ∧
    (guardianGets true false = "one furrow" ∧ guardianGets false false = "nothing") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 74).take 7 = ["אם", "טען", "ואמר", "חזרתי", "ולקחתיו", "ממנו", "נאמן"]) ∧
    (guardianGets f true = "row of palms") := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GuardianArguesForOrphans
