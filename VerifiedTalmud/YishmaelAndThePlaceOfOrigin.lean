import VerifiedTalmud.Catalog
/-! 18a:13. Rabbi Yishmael asks Rabbi Yehuda to specify the place. A classification with both a prohibited and a permitted locality cannot be reproduced by any constant verdict. The contrasting outcomes require distinct places of origin, although this line names neither place. -/
namespace Talmud.YishmaelAndThePlaceOfOrigin
open Catalog

def words : List String := ["דרש", "רבי", "יהודה", "בר", "אלעאי", "אברומא", "שריא", "אמר", "לפניו", "רבי", "ישמעאל", "ברבי", "יוסי", "רבי", "פריש", "כך", "אמר", "אבא", "של", "מקום", "פלוני", "אסורה", "של", "מקום", "פלוני", "מותרת"]

def distinguishes (verdict : Nat → Bool) := ∃ a b, verdict a = false ∧ verdict b = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 4 = ["רבי", "יהודה", "בר", "אלעאי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 9).take 4 = ["רבי", "ישמעאל", "ברבי", "יוסי"]) else
  false

theorem textualCase (f : Nat → Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 5).take 2 = ["אברומא", "שריא"] ∧
     (words.drop 13).take 13 = ["רבי", "פריש", "כך", "אמר", "אבא", "של", "מקום", "פלוני", "אסורה", "של", "מקום", "פלוני", "מותרת"]) ∧
    (distinguishes f → ∀ c : Bool, ¬ ∀ a, f a = c) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨a,b,ha,hb⟩ c h
  exact Bool.false_ne_true (ha.symm.trans ((h a).trans ((h b).symm.trans hb)))

theorem consequence (f : Nat → Bool) (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 18).take 8 = ["של", "מקום", "פלוני", "אסורה", "של", "מקום", "פלוני", "מותרת"]) ∧
    (f a = false → f b = true → a ≠ b) := by
  refine ⟨by decide, ?_⟩
  rintro u v rfl; exact Bool.false_ne_true (u.symm.trans v)

end Talmud.YishmaelAndThePlaceOfOrigin
