import VerifiedTalmud.Catalog
/-! 77a:9–10. The flags say David’s people were hungry, thirsty and weary; the Gemara asks whether weary means without washing. All three are listed. Preposition 0 is “in” a weary soul (drinking), 1 is “upon” a weary soul (washing). The verse says “upon”, so it speaks of washing. -/
namespace Talmud.ColdWaterUponAWearySoul
open Catalog

def paragraph9 : List String := ["ואי", "בעית", "אימא", "רחיצה", "דאיקרי", "ענוי", "מנא", "לן", "מהכא", "דכתיב", "(מלכים", "א", "ב,", "כו)", "ולאביתר", "הכהן", "אמר", "המלך", "ענתות", "לך", "על", "שדך", "כי", "איש", "מות", "אתה", "וביום", "הזה", "לא", "אמיתך", "כי", "נשאת", "[את]", "ארון", "ה'", "לפני", "דוד", "אבי", "וכי", "התענית", "בכל", "אשר", "התענה", "אבי", "וכתיב", "ביה", "בדוד", "(שמואל", "ב", "יז,", "כט)", "כי", "אמרו", "העם", "רעב", "ועיף", "וצמא", "במדבר", "רעב", "מלחם", "וצמא", "ממים", "עיף", "ממאי", "לאו", "מרחיצה", "ודילמא", "מנעילת", "הסנדל"]
def paragraph10 : List String := ["אלא", "אמר", "ר'", "יצחק", "מהכא", "(משלי", "כה,", "כה)", "מים", "קרים", "על", "נפש", "עיפה", "ודילמא", "משתיה", "מי", "כתיב", "בנפש", "עיפה", "על", "נפש", "עיפה", "כתיב"]

def words : List String := paragraph9 ++ paragraph10
abbrev davidAfflicted (hungry thirsty weary : Bool) : Bool := hungry && thirsty && weary
abbrev meansWashing (preposition : Nat) : Bool := preposition == 1

def inPassage (p : Person) : Bool :=
  if p = «abiathar» then decide ((words.drop 14).take 1 = ["ולאביתר"]) else
  if p = «king-david» then decide ((words.drop 36).take 1 = ["דוד"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 72).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «abiathar» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 54).take 4 = ["רעב", "ועיף", "וצמא", "במדבר"]) ∧
    (davidAfflicted true true true = true ∧ davidAfflicted true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abiathar» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 84).take 8 = ["מי", "כתיב", "בנפש", "עיפה", "על", "נפש", "עיפה", "כתיב"]) ∧
    (meansWashing 1 = true ∧ meansWashing 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ColdWaterUponAWearySoul
