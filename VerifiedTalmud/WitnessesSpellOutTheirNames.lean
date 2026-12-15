import VerifiedTalmud.Catalog
/-! 36a:7–8. The first flag says the witness wrote his full name, the second that his handwriting is known from elsewhere. A signature with only “I, so-and-so” was valid if his handwriting appeared elsewhere. The first flag says the document is a bill of divorce, the second that it was written after the ordinance. Then witnesses specify their full names. Rabban Gamliel is taken as Rabban Gamliel the Elder, who made the parallel ordinance in Mishna Gittin 4:2; this identification is assumed. -/
namespace Talmud.WitnessesSpellOutTheirNames
open Catalog

def paragraph7 : List String := ["כדתניא", "בראשונה", "היה", "כותב", "אני", "פלוני", "חתמתי", "עד", "אם", "כתב", "ידו", "יוצא", "ממקום", "אחר", "כשר", "ואם", "לאו", "פסול"]
def paragraph8 : List String := ["אמר", "רבן", "גמליאל", "תקנה", "גדולה", "התקינו", "שיהיו", "מפרשין", "שמותיהן", "בגיטין", "מפני", "תיקון", "העולם"]

def words : List String := paragraph7 ++ paragraph8
abbrev signatureValid (fullName handwritingKnown : Bool) : Bool := fullName || handwritingKnown
abbrev mustSpecify (divorceBill afterOrdinance : Bool) : Bool := divorceBill && afterOrdinance

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel-hazaken-(i)» then decide ((words.drop 19).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 8).take 7 = ["אם", "כתב", "ידו", "יוצא", "ממקום", "אחר", "כשר"]) ∧
    (signatureValid false h = h ∧ signatureValid true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabban-gamliel-hazaken-(i)» = true ∧
     (words.drop 24).take 4 = ["שיהיו", "מפרשין", "שמותיהן", "בגיטין"]) ∧
    (mustSpecify true a = a ∧ mustSpecify false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WitnessesSpellOutTheirNames
