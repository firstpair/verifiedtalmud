import VerifiedTalmud.Catalog
/-! 30a:17–20. Compare the underlying permissions in the two years before applying the full-day enactment. Hold dawn fixed and vary completion of the offering in the restored Temple case. -/
namespace Talmud.DawnInTwoOmerYears
open Catalog

def paragraph17 : List String := ["ושיהא", "יום", "הנף", "כולו", "אסור:"]
def paragraph18 : List String := ["גמ׳", "ומנלן", "דעבדינן", "זכר", "למקדש", "דאמר", "קרא", "(ירמיהו", "ל,", "יז)", "כי", "אעלה", "ארוכה", "לך", "וממכותיך", "ארפאך", "נאם", "ה'", "כי", "נדחה", "קראו", "לך", "ציון", "היא", "דורש", "אין", "לה", "מכלל", "דבעיא", "דרישה:"]
def paragraph19 : List String := ["ושיהא", "יום", "הנף", "כולו", "אסור:", "מ\"ט", "מהרה", "יבנה", "בית", "המקדש", "ויאמרו", "אשתקד", "מי", "לא", "אכלנו", "בהאיר", "מזרח", "עכשיו", "נמי", "ניכול"]
def paragraph20 : List String := ["ולא", "ידעי", "דאשתקד", "לא", "הוה", "עומר", "האיר", "מזרח", "התיר", "השתא", "דאיכא", "עומר", "עומר", "מתיר"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev underlying (temple dawn offered : Bool) := if temple then offered else dawn
abbrev copied (dawn : Bool) := dawn

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 12).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (t d o : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 46).take 9 = ["אשתקד", "מי", "לא", "אכלנו", "בהאיר", "מזרח", "עכשיו", "נמי", "ניכול"] ∧
     (words.drop 64).take 5 = ["השתא", "דאיכא", "עומר", "עומר", "מתיר"]) ∧
    (copied d = true ∧ underlying t d o = false ↔ t = true ∧ d = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 58).take 6 = ["לא", "הוה", "עומר", "האיר", "מזרח", "התיר"] ∧
     (words.drop 64).take 5 = ["השתא", "דאיכא", "עומר", "עומר", "מתיר"]) ∧
    (underlying false true o = underlying true true o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DawnInTwoOmerYears
