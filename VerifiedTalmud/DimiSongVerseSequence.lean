import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 35a:6–7. The account first comments on the later clause, then goes back to the opening. Compare the two explicit verse references and the order of quotation. The three words of the opening and two words introducing speech separate the start of the quotation from the address to Ishmael. -/
namespace Talmud.DimiSongVerseSequence
open Catalog

def paragraph6 : List String := ["השיאו", "לדבר", "אחר", "וכו':", "מאי", "(שיר", "השירים", "א,", "ב)", "כי", "טובים", "דודיך", "מיין", "כי", "אתא", "רב", "דימי", "אמר", "אמרה", "כנסת", "ישראל", "לפני", "הקב\"ה", "רבש\"ע", "עריבים", "עלי", "דברי", "דודיך", "יותר", "מיינה", "של", "תורה"]
def paragraph7 : List String := ["מ\"ש", "האי", "קרא", "דשייליה", "אר\"ש", "בן", "פזי", "ואיתימא", "ר\"ש", "בר", "אמי", "מרישיה", "דקרא", "קא\"ל", "(שיר", "השירים", "א,", "ב)", "ישקני", "מנשיקות", "פיהו", "אמר", "ליה", "ישמעאל", "אחי", "חשוק", "שפתותיך", "זו", "בזו", "ואל", "תבהל", "להשיב"]

def words : List String := paragraph6 ++ paragraph7
def firstCitation : Nat := 9
def openingWords : Nat := 50
def advice : Nat := 55

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 16).take 1 = ["דימי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 55).take 1 = ["ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((paragraph7.drop 4).take 3 = ["אר\"ש", "בן", "פזי"]) else
  false

theorem textualCase  :
    (participant «rabbi-shimon-b-pazzi» = true) ∧
    ((inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 4 = ["כי", "טובים", "דודיך", "מיין"] ∧
     (words.drop 13).take 4 = ["כי", "אתא", "רב", "דימי"] ∧
     (words.drop 43).take 3 = ["מרישיה", "דקרא", "קא\"ל"]) ∧
    (firstCitation < openingWords ∧ ((words.drop 5).take 5).take 4 = ((words.drop 46).take 5).take 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold firstCitation openingWords
  decide

theorem consequence  :
    (participant «rabbi-shimon-b-pazzi» = true) ∧
    ((inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 50).take 3 = ["ישקני", "מנשיקות", "פיהו"] ∧
     (words.drop 55).take 4 = ["ישמעאל", "אחי", "חשוק", "שפתותיך"]) ∧
    (advice = openingWords + 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold advice openingWords
  decide

end Talmud.DimiSongVerseSequence
