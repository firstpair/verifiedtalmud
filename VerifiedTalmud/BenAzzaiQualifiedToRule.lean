import VerifiedTalmud.Catalog
/-! 2b:4–5. The first flag marks acting on the court’s ruling, the second knowing that the court erred. Rava’s example is a scholar qualified to rule; Abaye answers that one who knows is a wilful transgressor. Either way such a scholar is not exempt. The flags are as before. The baraita on “in performing one” makes one who acts on his own liable, whatever he knows about the court. -/
namespace Talmud.BenAzzaiQualifiedToRule
open Catalog

def paragraph4 : List String := ["ראוי", "להוראה", "וכו':", "כגון", "מאן", "אמר", "רבא", "כגון", "שמעון", "בן", "עזאי", "ושמעון", "בן", "זומא", "א\"ל", "אביי", "כי", "האי", "גוונא", "מזיד", "הוא"]
def paragraph5 : List String := ["ולטעמיך", "הא", "דתניא", "(ויקרא", "ד,", "כז)", "בעשותה", "אחת", "יחיד", "העושה", "מפי", "עצמו", "חייב", "בהוראת", "ב\"ד", "פטור", "כיצד", "הורו", "ב\"ד", "שחלב", "מותר", "ונודע", "לאחד", "מהן", "שטעו", "או", "תלמיד", "יושב", "לפניהן", "וראוי", "להוראה", "כגון", "שמעון", "בן", "עזאי", "יכול", "יהא", "פטור", "ת\"ל", "בעשותה", "אחת", "יחיד", "העושה", "על", "פי", "עצמו", "חייב", "בהוראת", "ב\"ד", "פטור"]

def words : List String := paragraph4 ++ paragraph5
abbrev exempt (followsCourt knowsCourtErred : Bool) : Bool := followsCourt && !knowsCourtErred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 3 = ["אמר", "רבא", "כגון"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 7).take 4 = ["כגון", "שמעון", "בן", "עזאי"]) else
  if p = «shimon-b-zoma» then decide ((words.drop 11).take 3 = ["ושמעון", "בן", "זומא"]) else
  if p = «abaye» then decide ((words.drop 15).take 3 = ["אביי", "כי", "האי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 7 = ["כגון", "שמעון", "בן", "עזאי", "ושמעון", "בן", "זומא"]) ∧
    (exempt f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «shimon-b-zoma» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 29).take 5 = ["יחיד", "העושה", "מפי", "עצמו", "חייב"]) ∧
    (exempt false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BenAzzaiQualifiedToRule
