import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 22b:6–7. After the discussion of pigeon fitness by Yaakov Korha and Abaye, Zeira asks about both species. Assume a shared age classification, mature for doves and young for pigeons. The alternative posits an independent intermediate stage. Leave the classification unresolved. -/
namespace Talmud.BeginningOfYellowPlumage
open Catalog

def paragraph6 : List String := ["תני", "יעקב", "קרחה", "מאימתי", "בני", "יונה", "כשרים", "משיעלעו", "הוא", "תני", "לה", "והוא", "אמר", "לה", "(איוב", "לט,", "ל)", "אפרוחיו", "יעלעו", "דם", "אימת", "אמר", "אביי", "מכי", "שמיט", "גדפא", "מיניה", "ואתי", "דמא"]
def paragraph7 : List String := ["בעי", "רבי", "זירא", "האומר", "הרי", "עלי", "עולה", "מן", "התורים", "או", "מן", "בני", "היונה", "והביא", "תחלת", "הציהוב", "שבזה", "ושבזה", "מהו", "ספיקא", "הוי", "ונפיק", "או", "דילמא", "בריה", "הוי", "ולא", "נפיק"]

def words : List String := paragraph6 ++ paragraph7
abbrev eligiblePair (distinctStage mature : Bool) := (!distinctStage && mature,!distinctStage && !mature)

def inPassage (p : Person) : Bool :=
  if p = «yaakov-korha» then decide ((words.drop 1).take 2 = ["יעקב", "קרחה"]) else
  if p = «abaye» then decide ((words.drop 22).take 1 = ["אביי"]) else
  if p = «rav-zera» then decide ((words.drop 30).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «yaakov-korha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 7 = ["תני", "יעקב", "קרחה", "מאימתי", "בני", "יונה", "כשרים"] ∧
     (words.drop 20).take 3 = ["אימת", "אמר", "אביי"] ∧
     (words.drop 29).take 3 = ["בעי", "רבי", "זירא"] ∧
     (words.drop 48).take 3 = ["ספיקא", "הוי", "ונפיק"]) ∧
    ((eligiblePair false m).1 ≠ (eligiblePair false m).2) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d m : Bool) :
    (inPassage «yaakov-korha» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 42).take 6 = ["והביא", "תחלת", "הציהוב", "שבזה", "ושבזה", "מהו"] ∧
     (words.drop 51).take 6 = ["או", "דילמא", "בריה", "הוי", "ולא", "נפיק"]) ∧
    (eligiblePair d m = (false,false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

end Talmud.BeginningOfYellowPlumage
