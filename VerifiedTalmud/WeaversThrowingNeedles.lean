import VerifiedTalmud.Catalog
/-! 96b:9–10. Rabbi Yoshiya’s answer, as corrected: the stitchers of the Tabernacle curtains threw needles to one another. The flags mark the throwing and a distance of four cubits between them. If the stitchers sat within four cubits of each other, their throws prove nothing about four cubits. -/
namespace Talmud.WeaversThrowingNeedles
open Catalog

def paragraph9 : List String := ["זרק", "ד'", "אמות", "ברה\"ר", "מנלן", "דמיחייב", "אמר", "ר'", "יאשיה", "שכן", "אורגי", "יריעות", "זורקין", "מחטיהן", "זה", "לזה", "אורגין", "מחטין", "למה", "להו", "אלא", "שכן", "תופרי", "יריעות", "זורקין", "מחטיהן", "זה", "לזה"]
def paragraph10 : List String := ["ודילמא", "גבי", "הדדי", "הוו", "יתבי", "מטו", "הדדי", "במחטין", "דילמא", "בתוך", "ארבע", "הוו", "יתבי"]

def words : List String := paragraph9 ++ paragraph10
abbrev provesLiability (threwToEachOther satBeyondFourCubits : Bool) := threwToEachOther && satBeyondFourCubits

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 8).take 1 = ["יאשיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 21).take 7 = ["שכן", "תופרי", "יריעות", "זורקין", "מחטיהן", "זה", "לזה"]) ∧
    (provesLiability true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 36).take 5 = ["דילמא", "בתוך", "ארבע", "הוו", "יתבי"]) ∧
    (provesLiability t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WeaversThrowingNeedles
