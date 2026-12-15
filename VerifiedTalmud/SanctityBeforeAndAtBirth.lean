import VerifiedTalmud.Catalog
/-! 25a:1–5. Compare the birth reading attributed to Rabban Shimon ben Gamliel with the womb reading. Consider only the obstacle of preexisting sanctity. Contrast the firstborn rule with the baraita’s womb rule. -/
namespace Talmud.SanctityBeforeAndAtBirth
open Catalog

def paragraph1 : List String := ["אמאי", "אין", "קדושה", "חלה", "עליהן", "קסבר", "רשב\"ג", "ולדות", "קדשים", "בהוייתן", "הן", "קדושין", "דאי", "ס\"ד", "ממעי", "אמן", "הן", "קדושין", "אמאי", "אין", "קדושה", "חלה", "עליהן", "הא", "תפסתינהו", "קדושה", "דאימייהו", "אלא", "ש\"מ", "ולדי", "קדשים", "בהוייתן", "הן", "קדושים"]
def paragraph2 : List String := ["והאי", "תנא", "סבר", "ולדי", "קדשים", "ממעי", "אמן", "הן", "קדושים", "דת\"ר", "אילו", "(לא)", "נאמר", "בכור", "לא", "יקדיש", "הייתי", "אומר", "בכור", "לא", "יקדיש", "הקדישות", "ת\"ל", "(ויקרא", "כז,", "כו)", "איש", "אותו", "אותו", "אי", "אתה", "מקדיש", "אבל", "מקדיש", "אדם", "בכור", "הקדישות"]
def paragraph3 : List String := ["ועדיין", "אני", "אומר", "הוא", "לא", "יקדיש", "אבל", "יקדישוהו", "אחרים", "ת\"ל", "בבהמה", "בבהמה", "עסקתי"]
def paragraph4 : List String := ["יכול", "לא", "יקדישנו", "בבטן", "ת\"ל", "(ויקרא", "כז,", "כו)", "אשר", "יבוכר", "לה'", "משיבוכר", "לה'", "אי", "אתה", "מקדיש", "אבל", "אתה", "מקדיש", "בבטן"]
def paragraph5 : List String := ["יכול", "אף", "ולדי", "כל", "הקדשים", "כן", "ת\"ל", "אך", "חלק", "אלמא", "ס\"ל", "ולדי", "קדשים", "ממעי", "אמן", "הן", "קדושין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev alreadyHoly (born fromWomb : Bool) := born || fromWomb
abbrev openDesignation (born fromWomb : Bool) := !(alreadyHoly born fromWomb)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 6).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 9).take 3 = ["בהוייתן", "הן", "קדושין"] ∧
     (words.drop 14).take 4 = ["ממעי", "אמן", "הן", "קדושין"]) ∧
    (alreadyHoly b false ≠ alreadyHoly b true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 100).take 4 = ["אבל", "אתה", "מקדיש", "בבטן"] ∧
     (words.drop 104).take 6 = ["יכול", "אף", "ולדי", "כל", "הקדשים", "כן"] ∧
     (words.drop 111).take 2 = ["אך", "חלק"]) ∧
    (openDesignation b false = !b ∧ openDesignation b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SanctityBeforeAndAtBirth
