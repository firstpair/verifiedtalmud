import VerifiedTalmud.Catalog
/-! 107a:6–7. The numbers are the three appraisals. The individual is outvoted by the two, and the appraisal is two hundred. With the same coding: Ameimar says the minority view is void, and that is the halakha, against Rav Pappa’s averaging. When one says two hundred and two say a hundred, the verdict is a hundred. -/
namespace Talmud.ThreeAppraisersDisagree
open Catalog

def paragraph6 : List String := ["אמר", "רב", "פפא", "הלכתא", "בכל", "הני", "שמעתתא", "מקמצין", "אמימר", "אמר", "בטלה", "מחלוקת", "והלכתא", "בטלה", "מחלוקת:"]
def paragraph7 : List String := ["תנו", "רבנן", "שלשה", "שירדו", "לשום", "אחד", "אומר", "במנה", "ושנים", "אומרים", "במאתים", "אחד", "אומר", "במאתים", "ושנים", "אומרים", "במנה", "בטל", "יחיד", "במיעוטו"]

def words : List String := paragraph6 ++ paragraph7
abbrev verdict (a b c : Nat) : Nat := if a = b then a else if b = c then b else if a = c then a else (a + b + c) / 3

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["פפא", "הלכתא", "בכל"]) else
  if p = «amemar» then decide ((words.drop 8).take 3 = ["אמימר", "אמר", "בטלה"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 20).take 6 = ["אחד", "אומר", "במנה", "ושנים", "אומרים", "במאתים"]) ∧
    (verdict 100 200 200 = 200) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 8).take 7 = ["אמימר", "אמר", "בטלה", "מחלוקת", "והלכתא", "בטלה", "מחלוקת:"]) ∧
    (verdict 200 100 100 = 100 ∧ verdict 100 200 200 ≠ (100 + 200 + 200) / 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeAppraisersDisagree
