import VerifiedTalmud.Catalog
/-! 29b:7. Value 2 is immersion, 1 sanctifying hands and feet. One who defecated immersed; one who urinated sanctified his hands and feet. The first flag marks defecating, the second urinating. Rabbi Abba infers that the hands touched the body, so washing them is needed as well. -/
namespace Talmud.HandsSanctifiedAfterUrinating
open Catalog

def words : List String := ["זה", "הכלל", "היה", "במקדש", "בשלמא", "רגלים", "משום", "ניצוצות", "אלא", "ידים", "מאי", "טעמא", "אמר", "רבי", "אבא", "זאת", "אומרת"]

abbrev needs (covered urinated : Bool) : Nat := if covered then 2 else if urinated then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 12).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 4 = ["זה", "הכלל", "היה", "במקדש"]) ∧
    (needs true u = 2 ∧ needs false true = 1) := by
  refine ⟨by decide, ?_⟩
  simp [needs]

theorem consequence (c u : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 8).take 7 = ["אלא", "ידים", "מאי", "טעמא", "אמר", "רבי", "אבא"]) ∧
    ((needs c u == 0) = (!c && !u)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases u <;> decide

end Talmud.HandsSanctifiedAfterUrinating
