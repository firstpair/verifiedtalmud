import VerifiedTalmud.Catalog
/-! 98a:10–12. The flags mark whether a disputant gives the reason of remembering their origin and whether the fear of kingship. Rav Hisda and Rav Yitzhak bar Avdimi each give exactly one. The flags mark that the king is wicked and that he is a king. Kingship is honored even when the king is wicked; Rabbi Yannai derives the same from Moses before Pharaoh. -/
namespace Talmud.ShushanGateAndTheFearOfKingship
open Catalog

def paragraph10 : List String := ["רב", "חסדא", "ורב", "יצחק", "בר", "אבדימי", "חד", "אמר", "כדי", "שידעו", "מהיכן", "באו", "וחד", "אמר", "כדי", "שתהא", "אימת", "מלכות", "עליהן"]
def paragraph11 : List String := ["אמר", "ר'", "ינאי", "לעולם", "תהא", "אימת", "מלכות", "עליך", "שנאמר", "(שמות", "יא,", "ח)", "וירדו", "כל", "עבדיך", "אלה", "אלי", "והשתחוו", "לי", "לאמר", "ואילו", "לדידיה", "לא", "קאמר", "ליה"]
def paragraph12 : List String := ["ר'", "יוחנן", "אמר", "מהכא", "שנאמר", "(מלכים", "א", "יח,", "מו)", "ויד", "ה'", "היתה", "אל", "אליהו", "וישנס", "מתניו", "וירץ", "לפני", "אחאב", "עד", "באכה", "יזרעאלה:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev oneReasonEach (originView aweView : Bool) : Bool := originView != aweView
abbrev honorKing (wicked isKing : Bool) : Bool := isKing

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 3 = ["רב", "חסדא", "ורב"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 2).take 4 = ["ורב", "יצחק", "בר", "אבדימי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 19).take 3 = ["אמר", "ר'", "ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 3 = ["ר'", "יוחנן", "אמר"]) else
  if p = «elijah» then decide ((words.drop 56).take 3 = ["אל", "אליהו", "וישנס"]) else
  if p = «ahab» then decide ((words.drop 61).take 3 = ["לפני", "אחאב", "עד"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «elijah» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 6).take 13 = ["חד", "אמר", "כדי", "שידעו", "מהיכן", "באו", "וחד", "אמר", "כדי", "שתהא", "אימת", "מלכות", "עליהן"]) ∧
    (oneReasonEach true false = true ∧ oneReasonEach a a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «elijah» = true ∧
     inPassage «ahab» = true ∧
     (words.drop 60).take 5 = ["וירץ", "לפני", "אחאב", "עד", "באכה"]) ∧
    (honorKing w true = true ∧ honorKing true false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ShushanGateAndTheFearOfKingship
