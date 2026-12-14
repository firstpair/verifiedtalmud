import VerifiedTalmud.Catalog
/-! 68a:23–24. The first flag marks that the owner already despaired, the second that the thief slaughtered or sold. On Rav Sheshet’s reading, “entrenched in sin” only fits after despair. Reasons: 1 Rabbi Akiva, because he became entrenched in sin; 2 Rava, because he repeated the sin, which does not need despair. Rav Sheshet (rav-sheshet) cites Rabbi Akiva’s baraita. -/
namespace Talmud.FourOrFivefoldAfterDespair
open Catalog

def paragraph23 : List String := ["א\"ר", "ששת", "מנא", "אמינא", "לה", "דתניא", "א\"ר", "עקיבא", "מפני", "מה", "אמרה", "תורה", "טבח", "ומכר", "משלם", "ד'", "וה'", "מפני", "שנשתרש", "בחטא"]
def paragraph24 : List String := ["אימת", "אילימא", "לפני", "יאוש", "מי", "איכא", "נשתרש", "אלא", "לאו", "לאחר", "יאוש", "הוא", "אמר", "רבא", "מפני", "ששנה", "בחטא"]

def words : List String := paragraph23 ++ paragraph24
abbrev multiple (afterDespair slaughteredOrSold : Bool) : Bool := slaughteredOrSold && afterDespair
abbrev reasonOf (p : Person) : Nat := if p = «rabbi-akiva» then 1 else if p = «rava» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 1 = ["ששת"]) else
  if p = «rabbi-akiva» then decide ((words.drop 7).take 1 = ["עקיבא"]) else
  if p = «rava» then decide ((words.drop 32).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 8 = ["מי", "איכא", "נשתרש", "אלא", "לאו", "לאחר", "יאוש", "הוא"]) ∧
    (multiple d s = true ↔ (d = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 3 = ["מפני", "שנשתרש", "בחטא"] ∧
     (words.drop 34).take 3 = ["מפני", "ששנה", "בחטא"]) ∧
    (reasonOf «rabbi-akiva» = 1 ∧ reasonOf «rava» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourOrFivefoldAfterDespair
