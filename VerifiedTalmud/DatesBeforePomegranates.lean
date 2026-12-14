import VerifiedTalmud.Catalog
/-! 41b:4–5. In the verse of the seven kinds the pomegranate is fifth and the date honey seventh; these positions are supplied from the verse. Rav Hamnuna has namesakes and is not linked; the alternative author of the rule is abbreviated. He counts from each mention of “land”: the date is second after its “land” and the pomegranate fifth after the other. -/
namespace Talmud.DatesBeforePomegranates
open Catalog

def paragraph4 : List String := ["רב", "חסדא", "ורב", "המנונא", "הוו", "יתבי", "בסעודתא", "אייתו", "לקמייהו", "תמרי", "ורמוני", "שקל", "רב", "המנונא", "בריך", "אתמרי", "ברישא", "אמר", "ליה", "רב", "חסדא", "לא", "סבירא", "ליה", "מר", "להא", "דאמר", "רב", "יוסף", "ואיתימא", "ר'", "יצחק", "כל", "המוקדם", "בפסוק", "זה", "קודם", "לברכה"]
def paragraph5 : List String := ["אמר", "ליה", "זה", "שני", "לארץ", "וזה", "חמישי", "לארץ", "אמר", "ליה", "מאן", "יהיב", "לן", "נגרי", "דפרזלא", "ונשמעינך:"]

def words : List String := paragraph4 ++ paragraph5
abbrev blessedFirst (a b : Nat) := decide (a < b)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 27).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 32).take 6 = ["כל", "המוקדם", "בפסוק", "זה", "קודם", "לברכה"]) ∧
    (blessedFirst 5 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 40).take 6 = ["זה", "שני", "לארץ", "וזה", "חמישי", "לארץ"]) ∧
    (blessedFirst 2 5 = true ∧ blessedFirst 5 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DatesBeforePomegranates
