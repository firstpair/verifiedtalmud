import VerifiedTalmud.Catalog
/-! 51a:13–14. The flags mark a stipulation of the court and a written guarantee. The court’s stipulation alone makes him liable. The flags mark an explicit guarantee and the view that its omission is a scribal error. Rabbi Meir denies the scribal error, so a lien exists only when written. -/
namespace Talmud.GuaranteeOmittedNotAScribalError
open Catalog

def paragraph13 : List String := ["אימא", "סיפא", "כתב", "לה", "שדה", "שוה", "מנה", "תחת", "מאתים", "זוז", "ולא", "כתב", "לה", "כל", "נכסים", "דאית", "לי", "אחראין", "לכתובתיך", "חייב", "שהוא", "תנאי", "בית", "דין", "אתאן", "לר\"י", "דאמר", "אחריות", "טעות", "סופר", "הוא"]
def paragraph14 : List String := ["דאי", "רבי", "מאיר", "האמר", "אחריות", "לאו", "טעות", "סופר", "הוא", "דתנן", "מצא", "שטרי", "חוב", "אם"]

def words : List String := paragraph13 ++ paragraph14
abbrev payFull (courtStipulation wroteGuarantee : Bool) := courtStipulation || wroteGuarantee
abbrev lien (explicitGuarantee omissionIsError : Bool) := explicitGuarantee || omissionIsError

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 32).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 5 = ["חייב", "שהוא", "תנאי", "בית", "דין"]) ∧
    (payFull true w = true ∧ payFull false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 5 = ["אחריות", "לאו", "טעות", "סופר", "הוא"]) ∧
    (lien false false = false ∧ lien true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.GuaranteeOmittedNotAScribalError
