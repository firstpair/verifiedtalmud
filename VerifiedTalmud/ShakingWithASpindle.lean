import VerifiedTalmud.Catalog
/-! 123a:9–10. A true flag marks drawing from top to bottom. He later withdrew this statement. The ruling like the tanna treats indirect moving as permitted, which conflicts with a distinction by direction. -/
namespace Talmud.ShakingWithASpindle
open Catalog

def paragraph9 : List String := ["ר\"א", "בן", "תדאי", "אומר", "תוחבין", "בכוש", "או", "בכרכר", "והן", "מנערות", "מאיליהם", "אמר", "רב", "נחמן", "הלכה", "כר\"א", "בן", "תדאי"]
def paragraph10 : List String := ["למימרא", "דסבר", "רב", "נחמן", "טלטול", "מן", "הצד", "לא", "שמיה", "טלטול", "והאמר", "רב", "נחמן", "האי", "פוגלא", "מלמעל'", "למטה", "שרי", "ממטה", "למעלה", "אסיר", "הדר", "ביה", "רב", "נחמן", "מההיא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev radish (downward : Bool) := downward

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-thaddeus» then decide ((words.drop 2).take 1 = ["תדאי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 1 = ["נחמן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-eleazar-b-thaddeus» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 31).take 8 = ["האי", "פוגלא", "מלמעל'", "למטה", "שרי", "ממטה", "למעלה", "אסיר"]) ∧
    (radish d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u : Bool) :
    (inPassage «rebbi-eleazar-b-thaddeus» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 7 = ["תוחבין", "בכוש", "או", "בכרכר", "והן", "מנערות", "מאיליהם"]) ∧
    (radish true ≠ radish false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ShakingWithASpindle
