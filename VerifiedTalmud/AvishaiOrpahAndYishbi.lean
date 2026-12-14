import VerifiedTalmud.Catalog
/-! 95a:10–11. The rider is Avishai, who is named in the next paragraph of the span. David and Avishai are counted as one each. -/
namespace Talmud.AvishaiOrpahAndYishbi
open Catalog

def paragraph10 : List String := ["רכביה", "לפרדיה", "וקם", "ואזל", "קפצה", "ליה", "ארעא", "בהדי", "דקא", "מסגי", "חזייה", "לערפה", "אמיה", "דהוות", "נוולא", "כי", "חזיתיה", "פסקתה", "לפילכה", "שדתיה", "עילויה", "סברא", "למקטליה", "אמרה", "ליה", "עלם", "אייתי", "לי", "פלך", "פתקיה", "בריש", "מוחה", "וקטלה"]
def paragraph11 : List String := ["כד", "חזייה", "ישבי", "בנוב", "אמר", "השתא", "הוו", "בי", "תרין", "וקטלין", "לי", "פתקיה", "לדוד", "לעילא", "ודץ", "ליה", "לרומחיה", "אמר", "ניפול", "עלה", "ונקטל", "אמר", "אבישי", "שם", "אוקמיה", "לדוד", "בין", "שמיא", "לארעא"]

def words : List String := paragraph10 ++ paragraph11
abbrev slainBy (p : Person) : Option Person := if p = «orpah» then some «avishai» else none

def inPassage (p : Person) : Bool :=
  if p = «orpah» then decide ((words.drop 11).take 1 = ["לערפה"]) else
  if p = «yishbi» then decide ((words.drop 35).take 1 = ["ישבי"]) else
  if p = «avishai» then decide ((words.drop 55).take 1 = ["אבישי"]) else
  if p = «king-david» then decide ((words.drop 45).take 1 = ["לדוד"]) else
  false

theorem textualCase  :
    (inPassage «orpah» = true ∧
     inPassage «yishbi» = true ∧
     inPassage «avishai» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 29).take 4 = ["פתקיה", "בריש", "מוחה", "וקטלה"]) ∧
    (slainBy «orpah» = some «avishai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d a : Nat) :
    (inPassage «orpah» = true ∧
     inPassage «yishbi» = true ∧
     inPassage «avishai» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 38).take 6 = ["השתא", "הוו", "בי", "תרין", "וקטלין", "לי"]) ∧
    (d = 1 → a = 1 → d + a = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AvishaiOrpahAndYishbi
