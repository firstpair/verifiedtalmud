import VerifiedTalmud.Catalog
/-! 83b:8–9. His advice was heard at the court, and they said: let the reader of the letter be its bearer. Rabbi Elazar says he is removing thorns. The reply leaves that to the owner of the vineyard. -/
namespace Talmud.ThornsOfTheVineyard
open Catalog

def paragraph8 : List String := ["אישתמע", "מילתא", "בי", "מלכא", "אמרו", "קריינא", "דאיגרתא", "איהו", "ליהוי", "פרונקא", "אתיוה", "לרבי", "אלעזר", "ברבי", "שמעון", "וקא", "תפיס", "גנבי", "ואזיל", "שלח", "ליה", "ר'", "יהושע", "בן", "קרחה", "חומץ", "בן", "יין", "עד", "מתי", "אתה", "מוסר", "עמו", "של", "אלהינו", "להריגה"]
def paragraph9 : List String := ["שלח", "ליה", "קוצים", "אני", "מכלה", "מן", "הכרם", "שלח", "ליה", "יבא", "בעל", "הכרם", "ויכלה", "את", "קוציו", "יומא", "חד", "פגע", "ביה", "ההוא", "כובס", "קרייה", "חומץ", "בן", "יין", "אמר", "מדחציף", "כולי", "האי", "שמע", "מינה", "רשיעא", "הוא", "אמר", "להו", "תפסוהו", "תפסוהו"]

def words : List String := paragraph8 ++ paragraph9
abbrev appointed (gaveAdvice heardAtCourt : Bool) := gaveAdvice && heardAtCourt
abbrev mayRemoveThorns (thorn isOwner : Bool) := thorn && isOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 11).take 4 = ["לרבי", "אלעזר", "ברבי", "שמעון"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 22).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 5).take 5 = ["קריינא", "דאיגרתא", "איהו", "ליהוי", "פרונקא"]) ∧
    (appointed true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 45).take 6 = ["יבא", "בעל", "הכרם", "ויכלה", "את", "קוציו"]) ∧
    (mayRemoveThorns t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThornsOfTheVineyard
