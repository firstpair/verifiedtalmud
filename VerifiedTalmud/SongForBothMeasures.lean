import VerifiedTalmud.Catalog
/-! 60b:8–9. A true flag marks kindness and a false flag judgment. His proof reads the two divine names as the good measure and the measure of punishment. Praise is offered for both. -/
namespace Talmud.SongForBothMeasures
open Catalog

def paragraph8 : List String := ["אמר", "ר'", "אחא", "משום", "ר'", "לוי", "מאי", "קרא", "(תהלים", "קא,", "א)", "חסד", "ומשפט", "אשירה", "לך", "ה'", "אזמרה", "אם", "חסד", "אשירה", "ואם", "משפט", "אשירה"]
def paragraph9 : List String := ["רבי", "שמואל", "בר", "נחמני", "אמר", "מהכא", "(תהלים", "נו,", "יא)", "בה'", "אהלל", "דבר", "באלהים", "אהלל", "דבר", "בה'", "אהלל", "דבר", "זו", "מדה", "טובה", "באלהים", "אהלל", "דבר", "זו", "מדת", "פורענות"]

def words : List String := paragraph8 ++ paragraph9
abbrev sings (_kindness : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 5).take 1 = ["לוי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 24).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 17).take 6 = ["אם", "חסד", "אשירה", "ואם", "משפט", "אשירה"]) ∧
    (sings k = sings (!k)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-levi» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 41).take 3 = ["זו", "מדה", "טובה"] ∧
     (words.drop 47).take 3 = ["זו", "מדת", "פורענות"]) ∧
    (sings a = true ∧ sings b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SongForBothMeasures
