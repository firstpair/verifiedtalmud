import VerifiedTalmud.Catalog
/-! 54b:6. Assume the fifth is reckoned as a quarter of the principal, so that it is a fifth of the total. That reckoning comes from outside this paragraph. Rabbi Yehoshua ben Levi adds nothing to the principal in that case. -/
namespace Talmud.FifthOnFirstConsecration
open Catalog

def words : List String := ["ותיפוק", "ליה", "דהוה", "ליה", "הקדש", "שני", "ואמר", "רבי", "יהושע", "בן", "לוי", "אהקדש", "ראשון", "מוסיף", "חומש", "על", "הקדש", "שני", "אין", "מוסיף", "חומש", "אמר", "ליה", "רב", "פפי", "לרבינא", "הכי", "אמר", "רבא", "חומש", "כתחילת", "הקדש", "דמי"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 8).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rav-pappi» then decide ((words.drop 24).take 1 = ["פפי"]) else
  if p = «rava» then decide ((words.drop 28).take 1 = ["רבא"]) else
  false

theorem textualCase (v q p : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["אהקדש", "ראשון", "מוסיף", "חומש"]) ∧
    (v = 4*q → p = v + q → p = 5*q) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p v : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 6 = ["על", "הקדש", "שני", "אין", "מוסיף", "חומש"]) ∧
    (p = v → p - v = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FifthOnFirstConsecration
