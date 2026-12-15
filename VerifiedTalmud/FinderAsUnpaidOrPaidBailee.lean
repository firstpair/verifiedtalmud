import VerifiedTalmud.Catalog
/-! 29a:1–2. The first flag marks a finder treated as a paid bailee, the second that he used the money. The mishna exempts him when he did not use it, as an unpaid bailee is exempt for loss. The flags are as before. Rabba holds the finder is an unpaid bailee; Rav Yosef holds he is a paid bailee, who would be liable for loss even if he did not use the money. -/
namespace Talmud.FinderAsUnpaidOrPaidBailee
open Catalog

def paragraph1 : List String := ["אלא", "כשנשתמש", "בהן", "אבל", "לא", "נשתמש", "בהן", "אם", "אבדו", "פטור"]
def paragraph2 : List String := ["לימא", "תיהוי", "תיובתא", "דרב", "יוסף", "דאתמר", "שומר", "אבידה", "רבה", "אמר", "כש\"ח", "רב", "יוסף", "אמר", "כש\"ש"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableForLoss (paidBailee usedMoney : Bool) : Bool := paidBailee || usedMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 18).take 2 = ["רבה", "אמר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 3 = ["דרב", "יוסף", "דאתמר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 7 = ["אבל", "לא", "נשתמש", "בהן", "אם", "אבדו", "פטור"]) ∧
    (liableForLoss false u = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 4 = ["שומר", "אבידה", "רבה", "אמר"]) ∧
    (liableForLoss true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.FinderAsUnpaidOrPaidBailee
