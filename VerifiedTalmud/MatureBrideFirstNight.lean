import VerifiedTalmud.Catalog
/-! 64b:18. A true flag means she has previously seen blood. The limitation is the exact complement of the allowance. -/
namespace Talmud.MatureBrideFirstNight
open Catalog

def words : List String := ["אמר", "רב", "בוגרת", "נותנין", "לה", "לילה", "הראשון", "וה\"מ", "שלא", "ראתה", "אבל", "ראתה", "אין", "לה", "אלא", "בעילת", "מצוה", "ותו", "לא"]

abbrev wholeNight (saw : Bool) := !saw

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["בוגרת", "נותנין", "לה", "לילה", "הראשון"]) ∧
    (wholeNight s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 9 = ["אבל", "ראתה", "אין", "לה", "אלא", "בעילת", "מצוה", "ותו", "לא"]) ∧
    (wholeNight s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MatureBrideFirstNight
