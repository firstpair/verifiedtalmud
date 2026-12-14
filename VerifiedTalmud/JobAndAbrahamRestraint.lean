import VerifiedTalmud.Catalog
/-! 16a:14–15. Job is said to have taken a field, improved it and returned it. Job did not look at other women; Abraham did not look even at his own wife. -/
namespace Talmud.JobAndAbrahamRestraint
open Catalog

def paragraph14 : List String := ["דרש", "רבא", "מאי", "דכתיב", "(איוב", "כט,", "יג)", "ברכת", "אובד", "עלי", "תבא", "ולב", "אלמנה", "ארנין", "ברכת", "אובד", "עלי", "תבא", "מלמד", "שהיה", "גוזל", "שדה", "מיתומים", "ומשביחה", "ומחזירה", "להן", "ולב", "אלמנה", "ארנין", "דכל", "היכא", "דהוה", "(איכא)", "אלמנה", "דלא", "הוו", "נסבי", "לה", "הוה", "אזיל", "שדי", "שמיה", "עילווה", "והוו", "אתו", "נסבי", "לה"]
def paragraph15 : List String := ["(איוב", "ו,", "ב)", "לו", "שקול", "ישקל", "כעשי", "והותי", "במאזנים", "ישאו", "יחד", "אמר", "רב", "עפרא", "לפומיה", "דאיוב", "חברותא", "כלפי", "שמיא", "(איוב", "ט,", "לג)", "לו", "יש", "בינינו", "מוכיח", "ישת", "ידו", "על", "שנינו", "אמר", "רב", "עפרא", "לפומיה", "דאיוב", "כלום", "יש", "עבד", "שמוכיח", "את", "רבו", "(איוב", "לא,", "א)", "ברית", "כרתי", "לעיני", "ומה", "אתבונן", "על", "בתולה", "אמר", "רבא", "עפרא", "לפומיה", "דאיוב", "איהו", "באחרניתא", "אברהם", "אפילו", "בדידיה", "לא", "איסתכל", "דכתיב", "(בראשית", "יב,", "יא)", "הנה", "נא", "ידעתי", "כי", "אשה", "יפת", "מראה", "את", "מכלל", "דמעיקרא", "לא", "הוה", "ידע", "לה"]

def words : List String := paragraph14 ++ paragraph15
abbrev looked (p : Person) (ownWife : Bool) : Bool := if p = «abraham» then false else if p = «job-of-uz» then ownWife else true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["דרש", "רבא"]) else
  if p = «rav» then decide ((words.drop 58).take 3 = ["אמר", "רב", "עפרא"]) else
  if p = «job-of-uz» then decide ((words.drop 62).take 1 = ["דאיוב"]) else
  if p = «abraham» then decide ((words.drop 105).take 2 = ["אברהם", "אפילו"]) else
  false

theorem textualCase (field improvement returned : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 19).take 7 = ["שהיה", "גוזל", "שדה", "מיתומים", "ומשביחה", "ומחזירה", "להן"]) ∧
    (field + improvement = returned → 0 < improvement → field < returned) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 103).take 7 = ["איהו", "באחרניתא", "אברהם", "אפילו", "בדידיה", "לא", "איסתכל"]) ∧
    (looked «job-of-uz» false = false ∧ looked «job-of-uz» true = true ∧ looked «abraham» true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JobAndAbrahamRestraint
