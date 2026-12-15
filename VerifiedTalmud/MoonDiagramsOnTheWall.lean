import VerifiedTalmud.Catalog
/-! 24a:18–20. Rabban Gamliel (of Yavne) kept forms of the moon on a tablet and wall and asked witnesses “like this or like this?”; since the moon cannot be reproduced, its image is not a forbidden likeness. The flags of the second function mark an object that can be reproduced and an exact form. Only likenesses of attendants that can be reproduced, such as a house in the exact form of the Sanctuary or a candelabrum like the Temple’s; a different form is allowed. -/
namespace Talmud.MoonDiagramsOnTheWall
open Catalog

def paragraph18 : List String := ["מתני׳", "דמות", "צורות", "לבנה", "היו", "לו", "לרבן", "גמליאל", "בטבלא", "ובכותל", "בעלייתו", "שבהן", "מראה", "את", "ההדיוטות", "ואומר", "הכזה", "ראית", "או", "כזה:"]
def paragraph19 : List String := ["גמ׳", "ומי", "שרי", "והכתיב", "(שמות", "כ,", "כג)", "לא", "תעשון", "אתי", "לא", "תעשון", "כדמות", "שמשיי"]
def paragraph20 : List String := ["אמר", "אביי", "לא", "אסרה", "תורה", "אלא", "שמשין", "שאפשר", "לעשות", "כמותן", "כדתניא", "לא", "יעשה", "אדם", "בית", "תבנית", "היכל", "אכסדרה", "תבנית", "אולם", "חצר", "כנגד", "עזרה", "שלחן", "כנגד", "שלחן", "מנורה", "כנגד", "מנורה", "אבל", "עושה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev forbiddenImage (replicable exactForm : Bool) : Bool := replicable && exactForm
abbrev showedDiagrams (p : Person) : Bool := decide (p = «rabban-gamliel»)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 6).take 2 = ["לרבן", "גמליאל"]) else
  if p = «abaye» then decide ((words.drop 34).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 4 = ["הכזה", "ראית", "או", "כזה:"]) ∧
    (showedDiagrams «rabban-gamliel» = true ∧ forbiddenImage false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 36).take 8 = ["לא", "אסרה", "תורה", "אלא", "שמשין", "שאפשר", "לעשות", "כמותן"]) ∧
    (forbiddenImage true true = true ∧ forbiddenImage r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MoonDiagramsOnTheWall
