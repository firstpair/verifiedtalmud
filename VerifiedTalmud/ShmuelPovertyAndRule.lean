import VerifiedTalmud.Catalog
/-! 151b:12. Represent Shmuel’s contrast with two coordinates. Changing political subjection while retaining poverty changes the pair and preserves the second coordinate. In this restricted comparison only the first coordinate may change. With poverty initially present, preserving the second coordinate forces its continued presence. -/
namespace Talmud.ShmuelPovertyAndRule
open Catalog

def words : List String := ["ופליגא", "דשמואל", "דאמר", "שמואל", "אין", "בין", "העולם", "הזה", "לימות", "המשיח", "אלא", "שיעבוד", "מלכיות", "בלבד", "שנא'", "(דברים", "טו,", "יא)", "כי", "לא", "יחדל", "אביון", "מקרב", "הארץ"]

def profile (subject poor : Bool) := (subject,poor)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 1 = ["שמואל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 4 = ["אלא", "שיעבוד", "מלכיות", "בלבד"] ∧
     (words.drop 18).take 4 = ["כי", "לא", "יחדל", "אביון"]) ∧
    (profile true p ≠ profile false p ∧ (profile true p).2 = (profile false p).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (later : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 6 = ["אין", "בין", "העולם", "הזה", "לימות", "המשיח"] ∧
     (words.drop 18).take 6 = ["כי", "לא", "יחדל", "אביון", "מקרב", "הארץ"]) ∧
    ((profile true true).2 = (profile false later).2 ↔ later = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

end Talmud.ShmuelPovertyAndRule
