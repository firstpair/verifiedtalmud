import VerifiedTalmud.Catalog
/-! 76a:1. The initial reading attaches both conditions to both objects. Compare that reading for a ship with the objection that a movable is acquired by pulling. Hold the physical step complete. Under the later reading the writ is needed for assignment of the debt represented by the letters. A ship is acquired without that condition. -/
namespace Talmud.TheWritAfterTheShip
open Catalog

def words : List String := ["ובשטר"]
def context75bp16 : List String := ["לימא", "כהני", "תנאי", "דתניא", "ספינה", "נקנית", "במשיכה", "ר'", "נתן", "אומר", "ספינה", "ואותיות", "נקנות", "במשיכה"]
def context76ap3 : List String := ["שטר", "לספינה", "למה", "לי", "מטלטלי", "היא", "אלא", "לאו", "הכי", "קתני", "ספינה", "נקנית", "במשיכה", "ואותיות", "במסירה", "רבי", "נתן", "אומר", "ספינה", "במשיכה", "ואותיות", "בשטר"]
def context76ap5 : List String := ["כי", "פליגי", "באותיות", "והכי", "קאמר", "ליה", "ר'", "נתן", "לתנא", "קמא", "בספינה", "ודאי", "מודינא", "לך", "באותיות", "אי", "איכא", "שטר", "אין", "אי", "לא", "לא"]


def reading (literalBoth note pulled writ : Bool) := pulled && (!(literalBoth || note) || writ)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context75bp16.drop 7).take 3 = ["ר'", "נתן", "אומר"]) else
  false

theorem initialAttachment (pull doc : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (context76ap3.drop 0).take 6 = ["שטר", "לספינה", "למה", "לי", "מטלטלי", "היא"] ∧
     (words.drop 0).take 1 = ["ובשטר"]) ∧
    ((reading true false pull doc ≠ reading false false pull doc ↔ pull = true ∧ doc = false)) := by
  refine ⟨by decide, ?_⟩
  cases pull <;> cases doc <;> decide

theorem notes (doc : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (context76ap5.drop 14).take 8 = ["באותיות", "אי", "איכא", "שטר", "אין", "אי", "לא", "לא"] ∧
     (words.drop 0).take 1 = ["ובשטר"]) ∧
    (reading false false true doc = true ∧ reading false true true doc = doc) := by
  refine ⟨by decide, ?_⟩
  cases doc <;> decide

end Talmud.TheWritAfterTheShip
