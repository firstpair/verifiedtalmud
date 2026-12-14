import VerifiedTalmud.Catalog
/-! 19a:10–11. The flag is true for a Sage who holds that the days themselves were cancelled. Rav, and Rav Huna with him, hold that only the decree was cancelled; Rav Sheshet holds that the days were cancelled as well. One who did not cut his hair on the festival eve may not cut it after the festival while the thirty days continue. That holds on the view of Rav, not on that of Rav Sheshet. -/
namespace Talmud.DecreeVoidDaysRemain
open Catalog

def paragraph10 : List String := ["גמ׳", "אמר", "רב", "גזרת", "בטלו", "ימים", "לא", "בטלו", "וכן", "א\"ר", "הונא", "גזרת", "בטלו", "ימים", "לא", "בטלו", "ורב", "ששת", "אמר", "אפילו", "ימים", "נמי", "בטלו"]
def paragraph11 : List String := ["מ\"ט", "ימים", "לא", "בטלו", "שאם", "לא", "גילח", "ערב", "הרגל", "אסור", "לגלח", "אחר", "הרגל"]

def words : List String := paragraph10 ++ paragraph11
abbrev daysNullified (p : Person) : Bool := decide (p = «rav-sheshet»)
abbrev mayShaveAfter (daysGone : Bool) : Bool := daysGone

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["אמר", "רב"]) else
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["א\"ר", "הונא"]) else
  if p = «rav-sheshet» then decide ((words.drop 16).take 2 = ["ורב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 16).take 7 = ["ורב", "ששת", "אמר", "אפילו", "ימים", "נמי", "בטלו"]) ∧
    (daysNullified «rav» = false ∧ daysNullified «rav-huna» = false ∧ daysNullified «rav-sheshet» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 9 = ["שאם", "לא", "גילח", "ערב", "הרגל", "אסור", "לגלח", "אחר", "הרגל"]) ∧
    (mayShaveAfter (daysNullified «rav») = false ∧ mayShaveAfter (daysNullified «rav-sheshet») = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DecreeVoidDaysRemain
