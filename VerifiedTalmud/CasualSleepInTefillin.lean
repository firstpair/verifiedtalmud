import VerifiedTalmud.Catalog
/-! 26b:1. Casual sleep but not fixed sleep, against Rabbi Yaakov’s view stated before them. Rabbi Yaakov is linked to rabbi-yaakov-b-qorshai. As long as walking a hundred cubits. -/
namespace Talmud.CasualSleepInTefillin
open Catalog

def words : List String := ["ואינו", "אוחז", "בקציצה", "דברי", "רבי", "יעקב", "וחכמים", "אומרים", "ישן", "אדם", "בתפילין", "שינת", "עראי", "אבל", "לא", "שינת", "קבע", "וכמה", "שינת", "עראי", "כדי", "הילוך", "מאה", "אמה"]

abbrev mayWearAsleep (fixedSleep : Bool) (cubits : Nat) : Bool := !fixedSleep && cubits ≤ 100

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((words.drop 3).take 3 = ["דברי", "רבי", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 8).take 9 = ["ישן", "אדם", "בתפילין", "שינת", "עראי", "אבל", "לא", "שינת", "קבע"]) ∧
    (mayWearAsleep false 50 = true ∧ mayWearAsleep true 50 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     (words.drop 20).take 4 = ["כדי", "הילוך", "מאה", "אמה"]) ∧
    (mayWearAsleep false 100 = true ∧ mayWearAsleep false 101 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CasualSleepInTefillin
