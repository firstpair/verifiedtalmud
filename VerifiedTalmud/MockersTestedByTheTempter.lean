import VerifiedTalmud.Catalog
/-! 81a:14–15. The first flag marks one who mocks transgressors, the second the heavenly proclamation to beware of Rabbi Akiva and his Torah. Without it, the tempter says, his life would have been worth two ma’ah. The first flag marks that everyone is inside on the eve of Yom Kippur, the second that the pauper is outside. -/
namespace Talmud.MockersTestedByTheTempter
open Catalog

def paragraph14 : List String := ["ר'", "עקיבא", "הוה", "מתלוצץ", "בעוברי", "עבירה", "יומא", "חד", "אידמי", "ליה", "שטן", "כאיתתא", "בריש", "דיקלא", "נקטיה", "לדיקלא", "וקסליק", "ואזיל", "כי", "מטא", "לפלגיה", "דדיקלא", "שבקיה", "אמר", "אי", "לאו", "דמכרזי", "ברקיעא", "הזהרו", "ברבי", "עקיבא", "ותורתו", "שויתיה", "לדמך", "תרתי", "מעי"]
def paragraph15 : List String := ["פלימו", "הוה", "רגיל", "למימר", "כל", "יומא", "גירא", "בעיניה", "דשטן", "יומא", "חד", "מעלי", "יומא", "דכיפורי", "הוה", "אידמי", "ליה", "כעניא", "אתא", "קרא", "אבבא", "אפיקו", "ליה", "ריפתא", "אמר", "ליה", "יומא", "כי", "האידנא", "כולי", "עלמא", "גואי", "ואנא", "אבראי", "עייליה", "וקריבו", "ליה", "ריפתא", "אמר", "ליה", "יומא", "כי", "האידנא", "כולי", "עלמא", "אתכא", "ואנא", "לחודאי", "אתיוהו", "אותבוהו", "אתכא", "הוה", "יתיב", "מלא", "נפשיה", "שיחנא", "וכיבי", "עליה", "והוה", "קעביד", "ביה", "מילי", "דמאיס", "א\"ל"]

def words : List String := paragraph14 ++ paragraph15
abbrev endangered (mocksSinners heavenlyWarning : Bool) := mocksSinners && !heavenlyWarning
abbrev broughtInside (everyoneInside heOutside : Bool) := everyoneInside && heOutside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["ר'", "עקיבא", "הוה"]) else
  if p = «peleimu» then decide ((words.drop 36).take 3 = ["פלימו", "הוה", "רגיל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «peleimu» = true ∧
     (words.drop 24).take 8 = ["אי", "לאו", "דמכרזי", "ברקיעא", "הזהרו", "ברבי", "עקיבא", "ותורתו"]) ∧
    (endangered true false = true ∧ endangered true true = false ∧ endangered false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (o e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «peleimu» = true ∧
     (words.drop 62).take 8 = ["יומא", "כי", "האידנא", "כולי", "עלמא", "גואי", "ואנא", "אבראי"]) ∧
    (broughtInside true true = true ∧ broughtInside false o = false ∧ broughtInside e false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> decide

end Talmud.MockersTestedByTheTempter
