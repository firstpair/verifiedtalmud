import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14a:19–20. The first flag says the field was bought from the consecrator’s father; the second that the father died before the consecration. For Rabbi Yehuda a field fit to become ancestral is treated as ancestral either way. Rabbi Meir derives the ancestral status only where the father died before the son consecrated the field. -/
namespace Talmud.FieldBoughtFromHisFather
open Catalog

def paragraph19 : List String := ["שדה", "שאינה", "ראויה", "להיות", "שדה", "אחוזה", "יצתה", "זו", "שראויה", "להיות", "שדה", "אחוזה", "דברי", "רבי", "יהודה", "ור\"ש"]
def paragraph20 : List String := ["ר'", "מאיר", "אומר", "מנין", "ללוקח", "שדה", "מאביו", "ומת", "אביו", "ואחר", "כך", "הקדישה", "מנין", "שתהא", "לפניו", "כשדה", "אחוזה"]

def words : List String := paragraph19 ++ paragraph20
abbrev ancestralForYehuda (boughtFromFather _fatherDiedFirst : Bool) : Bool := boughtFromFather
abbrev ancestralForMeir (boughtFromFather fatherDiedFirst : Bool) : Bool := boughtFromFather && fatherDiedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 16).take 3 = ["ר'", "מאיר", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph19.drop 15).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (d : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 6 = ["יצתה", "זו", "שראויה", "להיות", "שדה", "אחוזה"]) ∧
    (ancestralForYehuda true d = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 9 = ["מנין", "ללוקח", "שדה", "מאביו", "ומת", "אביו", "ואחר", "כך", "הקדישה"]) ∧
    (ancestralForMeir true d = d ∧ ancestralForMeir false d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FieldBoughtFromHisFather
