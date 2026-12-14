import VerifiedTalmud.Catalog
/-! 32a:9–10. The flags mark the phrase “I am the Lord your God” and its juxtaposition with “in the seventh month”. Rabbi reads Kingship from the two together. The flags mark that remembrances are said and that kingship verses are said. The phrase is a paradigm: wherever remembrances are said, kingship verses accompany them. -/
namespace Talmud.KingshipWithRemembrances
open Catalog

def paragraph9 : List String := ["מנין", "שאומרים", "מלכיות", "תניא", "רבי", "אומר", "(ויקרא", "כג,", "כב)", "אני", "ה'", "אלהיכם", "ובחדש", "השביעי", "זו", "מלכות"]
def paragraph10 : List String := ["רבי", "יוסי", "בר", "יהודה", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(במדבר", "י,", "י)", "והיו", "לכם", "לזכרון", "לפני", "אלהיכם", "שאין", "תלמוד", "לומר", "אני", "ה'", "אלהיכם", "ומה", "תלמוד", "לומר", "אני", "ה'", "אלהיכם", "זה", "בנה", "אב", "לכל", "מקום", "שנאמר", "בו", "זכרונות", "יהיו", "מלכיות", "עמהן"]

def words : List String := paragraph9 ++ paragraph10
abbrev rabbiReads (iAmTheLord seventhMonth : Bool) : Bool := iAmTheLord && seventhMonth
abbrev accompanies (remembrances kingship : Bool) : Bool := !remembrances || kingship

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 3 = ["תניא", "רבי", "אומר"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 16).take 5 = ["רבי", "יוסי", "בר", "יהודה", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 9).take 7 = ["אני", "ה'", "אלהיכם", "ובחדש", "השביעי", "זו", "מלכות"]) ∧
    (rabbiReads true true = true ∧ rabbiReads a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 54).take 3 = ["יהיו", "מלכיות", "עמהן"]) ∧
    (accompanies true k = k ∧ accompanies false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KingshipWithRemembrances
