import VerifiedTalmud.Catalog
/-! 134a:8–10. The mishna exempts him, since the priest is the claimant and must bring proof. The first flag is slaughter after the conversion; the second that this is certain. In ant holes behind the reapers the upper grain goes to the poor and the lower to the owner; within the standing crop all belongs to the owner. The first flag is behind the reapers; the second the upper layer. -/
namespace Talmud.UncertainGiftsAndAntHoles
open Catalog

def paragraph8 : List String := ["מתני׳", "גר", "שנתגייר", "והיתה", "לו", "פרה", "נשחטה", "עד", "שלא", "נתגייר", "פטור", "משנתגייר", "חייב", "ספק", "פטור", "שהמוציא", "מחבירו", "עליו", "הראיה:"]
def paragraph9 : List String := ["גמ׳", "כי", "אתא", "רב", "דימי", "אמר", "רמי", "ליה", "רבי", "שמעון", "בן", "לקיש", "לר'", "יוחנן", "תנן", "ספק", "פטור", "אלמא", "ספיקא", "לקולא"]
def paragraph10 : List String := ["ורמינהו", "חורי", "הנמלים", "שבתוך", "הקמה", "הרי", "אלו", "של", "בעל", "הבית", "ושלאחר", "הקוצרים", "העליונים", "לעניים", "והתחתונים", "של", "בעל", "הבית"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev owesGifts (afterConversion certain : Bool) := afterConversion && certain
abbrev toPoor (afterReapers upper : Bool) := afterReapers && upper

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 20).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 27).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["ספק", "פטור", "שהמוציא", "מחבירו", "עליו"]) ∧
    (owesGifts a false = false ∧ owesGifts true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 8 = ["ושלאחר", "הקוצרים", "העליונים", "לעניים", "והתחתונים", "של", "בעל", "הבית"]) ∧
    (toPoor true u = u ∧ toPoor false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UncertainGiftsAndAntHoles
