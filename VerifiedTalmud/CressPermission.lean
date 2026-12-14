import VerifiedTalmud.Catalog
/-! 49a:7. Record the permission in the direction his own statement gives it. The objection infers seniority from the direction of the permission. -/
namespace Talmud.CressPermission
open Catalog

def words : List String := ["למימרא", "דרבי", "יהושע", "בן", "לוי", "קשיש", "והאמר", "רבי", "יהושע", "בן", "לוי", "לי", "התיר", "רבי", "חנינא", "לשתות", "שחליים", "בשבת"]

abbrev permittedBy (p : Person) : Option Person := if p = «rabbi-yehoshua-b-levi» then some «rabbi-chanina-b-chama» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 14).take 1 = ["חנינא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 11).take 7 = ["לי", "התיר", "רבי", "חנינא", "לשתות", "שחליים", "בשבת"]) ∧
    (permittedBy «rabbi-yehoshua-b-levi» = some «rabbi-chanina-b-chama») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 6 = ["למימרא", "דרבי", "יהושע", "בן", "לוי", "קשיש"]) ∧
    (permittedBy «rabbi-chanina-b-chama» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CressPermission
