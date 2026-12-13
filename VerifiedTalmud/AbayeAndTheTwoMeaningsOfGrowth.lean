import VerifiedTalmud.Catalog
/-! 40b:14–15. Classify the produce by growth from the ground and nourishment from it. Only growth without that source of nourishment distinguishes the broad wording from the narrow wording. Hold the fact of growth fixed. A change of nourishment can affect the narrower classification when growth is present but can never change the broader classification. -/
namespace Talmud.AbayeAndTheTwoMeaningsOfGrowth
open Catalog

def paragraph14 : List String := ["גמ׳", "תנו", "רבנן", "על", "דבר", "שאין", "גדולו", "מן", "הארץ", "כגון", "בשר", "בהמות", "חיות", "ועופות", "ודגים", "אומר", "שהכל", "נהיה", "בדברו", "על", "החלב", "ועל", "הביצים", "ועל", "הגבינה", "אומר", "שהכל", "על", "הפת", "שעפשה", "ועל", "היין", "שהקרים", "ועל", "התבשיל", "שעבר", "צורתו", "אומר", "שהכל", "על", "המלח", "ועל", "הזמית", "ועל", "כמהין", "ופטריות", "אומר", "שהכל", "למימרא", "דכמהין", "ופטריות", "לאו", "גדולי", "קרקע", "נינהו", "והתניא", "הנודר", "מפירות", "הארץ", "אסור", "בפירות", "הארץ", "ומותר", "בכמהין", "ופטריות", "ואם", "אמר", "כל", "גדולי", "קרקע", "עלי", "אסור", "אף", "בכמהין", "ופטריות"]
def paragraph15 : List String := ["אמר", "אביי", "מירבא", "רבו", "מארעא", "מינקי", "לא", "ינקי", "מארעא"]

def words : List String := paragraph14 ++ paragraph15
def vow (broad grows nourished : Bool) := grows && (broad || nourished)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 76).take 1 = ["אביי"]) else
  false

theorem textualCase (g n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 56).take 3 = ["הנודר", "מפירות", "הארץ"] ∧
     (words.drop 65).take 6 = ["ואם", "אמר", "כל", "גדולי", "קרקע", "עלי"] ∧
     (words.drop 77).take 7 = ["מירבא", "רבו", "מארעא", "מינקי", "לא", "ינקי", "מארעא"]) ∧
    (vow true g n ≠ vow false g n ↔ g = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases n <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 62).take 3 = ["ומותר", "בכמהין", "ופטריות"] ∧
     (words.drop 71).take 4 = ["אסור", "אף", "בכמהין", "ופטריות"] ∧
     (words.drop 80).take 4 = ["מינקי", "לא", "ינקי", "מארעא"]) ∧
    (vow true g true = vow true g false ∧ (vow false g true ≠ vow false g false ↔ g = true)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.AbayeAndTheTwoMeaningsOfGrowth
