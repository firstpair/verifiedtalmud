import VerifiedTalmud.Catalog
/-! 11a:7–8. Isolate the convert among the three cases of girls below the stated age. Compare the two proposed explanations for conversion as a minor, holding the age qualification fixed. Assume the child is content to accompany the converting father. That case is consistent both with and without independent authority for a court acting alone. -/
namespace Talmud.TheChildWhoConvertsWithAParent
open Catalog

def paragraph7 : List String := ["לימא", "מסייע", "ליה", "הגיורת", "והשבויה", "והשפחה", "שנפדו", "ושנתגיירו", "ושנשתחררו", "פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד", "מאי", "לאו", "דאטבלינהו", "על", "דעת", "בית", "דין"]
def paragraph8 : List String := ["לא", "הכא", "במאי", "עסקינן", "בגר", "שנתגיירו", "בניו", "ובנותיו", "עמו", "דניחא", "להו", "במאי", "דעביד", "אבוהון"]

def words : List String := paragraph7 ++ paragraph8
def context11ap3 : List String := ["גמ׳", "אמר", "רב", "הונא", "גר", "קטן", "מטבילין", "אותו", "על", "דעת", "בית", "דין"]
def accounted (withFather courtAuthority : Bool) := withFather || courtAuthority
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context11ap3.drop 1).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (family : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 3 = ["הגיורת", "והשבויה", "והשפחה"] ∧
     (words.drop 9).take 6 = ["פחותות", "מבנות", "שלש", "שנים", "ויום", "אחד"] ∧
     (words.drop 15).take 7 = ["מאי", "לאו", "דאטבלינהו", "על", "דעת", "בית", "דין"]) ∧
    (((context11ap3.drop 4).take 8 = ["גר", "קטן", "מטבילין", "אותו", "על", "דעת", "בית", "דין"]) ∧ (accounted family true ≠ accounted family false ↔ family = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases family <;> decide

theorem consequence (court : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 26).take 10 = ["בגר", "שנתגיירו", "בניו", "ובנותיו", "עמו", "דניחא", "להו", "במאי", "דעביד", "אבוהון"]) ∧
    (((context11ap3.drop 4).take 8 = ["גר", "קטן", "מטבילין", "אותו", "על", "דעת", "בית", "דין"]) ∧ (accounted true court = true ∧ (accounted false court = true ↔ court = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases court <;> decide

end Talmud.TheChildWhoConvertsWithAParent
