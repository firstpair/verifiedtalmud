import VerifiedTalmud.Catalog
/-! 31a:3–4. The flags mark a festival and reading its portion in its own time. Each festival’s portion is read at its time. The value is the haftara: 1 for Gilgal, 2 for Josiah’s Passover; the flags mark the second day and the two-day practice outside the Land. The first day reads Gilgal; the added second day reads Josiah. -/
namespace Talmud.GilgalThenJosiah
open Catalog

def paragraph3 : List String := ["שנאמר", "(ויקרא", "כג,", "מד)", "וידבר", "משה", "את", "מועדי", "ה'", "אל", "בני", "ישראל", "מצותן", "שיהו", "קורין", "כל", "אחד", "ואחד", "בזמנו:"]
def paragraph4 : List String := ["גמ׳", "ת\"ר", "בפסח", "קורין", "בפרשת", "מועדות", "ומפטירין", "בפסח", "(יהושע", "ה,", "י)", "גלגל", "והאידנא", "דאיכא", "תרי", "יומי", "יומא", "קמא", "בפסח", "גלגל", "ולמחר", "בפסח", "(מלכים", "ב", "כג,", "טז)", "יאשיהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev readOwn (festival inItsTime : Bool) : Bool := festival && inItsTime
abbrev haftaraOf (secondDay diaspora : Bool) : Nat := if secondDay && diaspora then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 2 = ["וידבר", "משה"]) else
  if p = «josiah» then decide ((words.drop 45).take 1 = ["יאשיהו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «moses» = true ∧
     inPassage «josiah» = true ∧
     (words.drop 12).take 6 = ["מצותן", "שיהו", "קורין", "כל", "אחד", "ואחד"]) ∧
    (readOwn true true = true ∧ readOwn f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «moses» = true ∧
     inPassage «josiah» = true ∧
     (words.drop 35).take 11 = ["יומא", "קמא", "בפסח", "גלגל", "ולמחר", "בפסח", "(מלכים", "ב", "כג,", "טז)", "יאשיהו"]) ∧
    (haftaraOf false d = 1 ∧ haftaraOf true true = 2) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GilgalThenJosiah
