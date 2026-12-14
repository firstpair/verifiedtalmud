import VerifiedTalmud.Catalog
/-! 128a:13–15. Blood that came out between the cutting of the two signs is blood of slaughter for Rabbi Meir, who counts slaughter from beginning to end, and blood of a wound for Rabbi Shimon. The first flag takes Rabbi Meir’s view, the second blood between the signs. They disagree whether the slaughter itself renders the food susceptible to impurity, not about the blood; the flags mark the slaughter and the blood as preparing it. -/
namespace Talmud.BloodBetweenTheTwoSigns
open Catalog

def paragraph13 : List String := ["רב", "אחא", "בריה", "דרב", "איקא", "אמר", "בנתקנח", "הדם", "בין", "סימן", "לסימן", "קמיפלגי"]
def paragraph14 : List String := ["מר", "סבר", "ישנה", "לשחיטה", "מתחלה", "ועד", "סוף", "והאי", "דם", "שחיטה", "הוא", "ומר", "סבר", "אינה", "לשחיטה", "אלא", "לסוף", "והאי", "דם", "מכה", "הוא"]
def paragraph15 : List String := ["רב", "אשי", "אמר", "בשחיטה", "מכשרת", "ולא", "דם", "קמיפלגי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev slaughterBlood (meirView betweenSigns : Bool) := !betweenSigns || meirView
abbrev susceptible (slaughterPrepares bloodPrepares : Bool) := slaughterPrepares || bloodPrepares

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 0).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 9 = ["ישנה", "לשחיטה", "מתחלה", "ועד", "סוף", "והאי", "דם", "שחיטה", "הוא"]) ∧
    (slaughterBlood true true = true ∧ slaughterBlood false true = false ∧ slaughterBlood m false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 36).take 5 = ["בשחיטה", "מכשרת", "ולא", "דם", "קמיפלגי"]) ∧
    (susceptible true false = true ∧ susceptible false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodBetweenTheTwoSigns
