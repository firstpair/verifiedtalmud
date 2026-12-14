import VerifiedTalmud.Catalog
/-! 107a:14. The first flag marks Rav Ḥisda’s reading, ornaments; the second marks the item as an ornament rather than charity money. On his reading ornaments are withheld, and charity all the more so. Rav Yosef reads “something else” as charity money, so charity is withheld but ornaments are not. -/
namespace Talmud.SomethingElseWithheldFromTheWife
open Catalog

def words : List String := ["מאי", "דבר", "אחר", "רב", "חסדא", "אמר", "תכשיט", "רב", "יוסף", "אמר", "צדקה", "מ\"ד", "תכשיט", "כל", "שכן"]

abbrev withheld (ornamentView isOrnament : Bool) : Bool := !isOrnament || ornamentView

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 7).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 4 = ["רב", "חסדא", "אמר", "תכשיט"]) ∧
    (withheld true j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 3 = ["תכשיט", "כל", "שכן"]) ∧
    (withheld v false = true ∧ withheld false true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SomethingElseWithheldFromTheWife
