import VerifiedTalmud.Catalog
/-! 28b:7–10. The flags record whether the ruling follows Shammai and whether the person is an infant. Shammai is stringent and obliges even an infant in the sukka; the mishna’s first opinion does not. The flags record whether the study is recitation and whether it is deep analysis. Recitation of Bible and Mishna is done in the sukka; analysis outside. -/
namespace Talmud.SukkaAsDwellingAndStudy
open Catalog

def paragraph7 : List String := ["מעשה", "וילדה", "כלתו", "כו':", "מעשה", "לסתור", "חסורי", "מחסר'", "והכי", "קתני", "ושמאי", "מחמיר", "ומעשה", "נמי", "וילדה", "כלתו", "של", "שמאי", "הזקן", "ופחת", "את", "המעזיבה", "וסיכך", "על", "המטה", "בשביל", "הקטן:"]
def paragraph8 : List String := ["מתני׳", "כל", "שבעת", "הימים", "אדם", "עושה", "סוכתו", "קבע", "וביתו", "עראי", "ירדו", "גשמים", "מאימתי", "מותר", "לפנות", "משתסרח", "המקפה", "משלו", "משל", "למה", "הדבר", "דומה", "לעבד", "שבא", "למזוג", "כוס", "לרבו", "ושפך", "לו", "קיתון", "על", "פניו:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "כל", "שבעת", "הימים", "אדם", "עושה", "סוכתו", "קבע", "וביתו", "עראי", "כיצד", "היו", "לו", "כלים", "נאים", "מעלן", "לסוכה", "מצעות", "נאות", "מעלן", "לסוכה", "אוכל", "ושותה", "ומטייל", "בסוכה", "מה\"מ", "דת\"ר", "(ויקרא", "כג,", "מב)", "תשבו", "כעין", "תדורו", "מכאן", "אמרו", "כל", "שבעת", "הימים", "עושה", "אדם", "סוכתו", "קבע", "וביתו", "עראי", "כיצד", "היו", "לו", "כלים", "נאים", "מעלן", "לסוכה", "מצעות", "נאות", "מעלן", "לסוכה", "אוכל", "ושות'", "ומטייל", "בסוכה", "ומשנן", "בסוכה"]
def paragraph10 : List String := ["איני", "והאמר", "רבא", "מקרא", "ומתנא", "במטללתא", "ותנוי", "בר", "ממטללתא", "ל\"ק", "הא", "במגרס", "הא", "בעיוני"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev obligated (shammaiView infant : Bool) := !infant || shammaiView
abbrev studyInSukka (recitation deepAnalysis : Bool) := recitation && !deepAnalysis

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 17).take 2 = ["שמאי", "הזקן"]) else
  if p = «rava» then decide ((words.drop 122).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 8 = ["ופחת", "את", "המעזיבה", "וסיכך", "על", "המטה", "בשביל", "הקטן:"]) ∧
    (obligated s true = s ∧ obligated s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «rava» = true ∧
     (words.drop 131).take 4 = ["הא", "במגרס", "הא", "בעיוני"]) ∧
    (studyInSukka r d = true ↔ r = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

end Talmud.SukkaAsDwellingAndStudy
