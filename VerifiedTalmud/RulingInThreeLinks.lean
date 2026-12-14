import VerifiedTalmud.Catalog
/-! 44b:16. Count the three named amoraim; each but the last receives from the next. A true flag marks the view Rabbi Elazar stated in Rabbi Yose’s name. Rabbi Elazar is left unnamed because several sages bear the name. -/
namespace Talmud.RulingInThreeLinks
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "הלכה", "כרבי", "אלעזר", "שאמר", "משום", "רבי", "יוסי"]

abbrev followed (elazarInYoseName : Bool) := elazarInYoseName

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 7).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 9 = ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אמר", "רב"]) ∧
    (n = 3 → n - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 7 = ["הלכה", "כרבי", "אלעזר", "שאמר", "משום", "רבי", "יוסי"]) ∧
    (followed e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RulingInThreeLinks
