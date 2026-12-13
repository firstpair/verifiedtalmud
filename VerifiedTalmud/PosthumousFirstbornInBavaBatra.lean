import VerifiedTalmud.Catalog
import VerifiedTalmud.RavaAndThePosthumousFirstborn
/-! 142b:5. The first twenty-four words match the parallel report of Rava. Under its share model a shortfall from twice the ordinary portion identifies a birth after death exactly when the ordinary portion is positive. For any two birth dates later than the father’s death, the loss of the extra portion is the same and equals the ordinary share. The proof reuses Rava’s earlier calculation twice. -/
namespace Talmud.PosthumousFirstbornInBavaBatra
open Catalog

def words : List String := ["בסורא", "מתנו", "הכי", "בפומבדיתא", "מתנו", "הכי", "אמר", "מר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "בכור", "שנולד", "לאחר", "מיתת", "אביו", "אינו", "נוטל", "פי", "שנים", "מאי", "טעמא", "יכיר", "אמר", "רחמנא", "והא", "ליתא", "דיכיר", "והלכתא", "ככל", "הני", "לישני", "דאמר", "מר", "בריה", "דרב", "יוסף", "משמיה", "דרבא"]

open RavaAndThePosthumousFirstborn

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["משמיה", "דרבא"]) else
  false

theorem textualCase (s b d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 9 = ["בכור", "שנולד", "לאחר", "מיתת", "אביו", "אינו", "נוטל", "פי", "שנים"] ∧
     (words.drop 30).take 4 = ["והלכתא", "ככל", "הני", "לישני"]) ∧
    (Talmud.PosthumousFirstbornInBavaBatra.words.take 24 = RavaAndThePosthumousFirstborn.words.take 24 ∧ (allotment s b d < 2*s ↔ d < b ∧ 0 < s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide,?_⟩
  by_cases h : d < b
  · simpa [h] using (RavaAndThePosthumousFirstborn.consequence s b d).2 h
  · simp [allotment,eligible,Nat.le_of_not_gt h,h]

theorem consequence (s b c d : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 8 = ["מאי", "טעמא", "יכיר", "אמר", "רחמנא", "והא", "ליתא", "דיכיר"]) ∧
    (d < b → d < c → 2*s - allotment s b d = 2*s - allotment s c d ∧ 2*s - allotment s c d = s) := by
  refine ⟨by decide, ?_⟩
  intro hb hc
  have u := (RavaAndThePosthumousFirstborn.textualCase s b d).2 hb
  have v := (RavaAndThePosthumousFirstborn.textualCase s c d).2 hc
  exact ⟨u.trans v.symm,v⟩

end Talmud.PosthumousFirstbornInBavaBatra
