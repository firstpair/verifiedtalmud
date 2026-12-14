import VerifiedTalmud.Catalog
/-! 139b:5. The flag records that pomegranates were actually hung in the strainer first. Read the statement of Rabba bar Rav Huna without the condition and compare. -/
namespace Talmud.StrainerPomegranates
open Catalog

def words : List String := ["אמר", "רבה", "בר", "רב", "הונא", "מערים", "אדם", "על", "המשמרת", "ביו\"ט", "לתלות", "בה", "רמונים", "ותולה", "בה", "שמרים", "אמר", "רב", "אשי", "והוא", "דתלה", "בה", "רמונים"]

abbrev plain (_hung : Bool) := true
abbrev qualified (hung : Bool) := hung

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 1).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav-ashi» then decide ((words.drop 18).take 1 = ["אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 4 = ["והוא", "דתלה", "בה", "רמונים"]) ∧
    (qualified h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["לתלות", "בה", "רמונים", "ותולה", "בה", "שמרים"]) ∧
    (plain h ≠ qualified h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.StrainerPomegranates
