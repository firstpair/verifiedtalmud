import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 110b:9. The number is the cups of wine already drunk; isparagus is added only where it makes an even count odd. For any count of cups, counting isparagus as Rav Ḥinnana son of Rabbi Yehoshua rules leaves an odd number. -/
namespace Talmud.IsparagusCombinesOnlyForTheGood
open Catalog

def words : List String := ["אמר", "רב", "חיננא", "בריה", "דרבי", "יהושע", "איספרגוס", "מצטרף", "לטובה", "ואין", "מצטרף", "לרעה"]

abbrev counted (cups : Nat) : Nat := if cups % 2 = 0 then cups + 1 else cups
abbrev teacher (p : Person) (cups : Nat) : Nat := if p = «rav-hinnana-b-rabbi-yehoshua» then counted cups else cups

def inPassage (p : Person) : Bool :=
  if p = «rav-hinnana-b-rabbi-yehoshua» then decide ((words.drop 1).take 5 = ["רב", "חיננא", "בריה", "דרבי", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-hinnana-b-rabbi-yehoshua» = true ∧
     (words.drop 6).take 3 = ["איספרגוס", "מצטרף", "לטובה"]) ∧
    (counted 2 = 3 ∧ counted 3 = 3 ∧ teacher «rav-hinnana-b-rabbi-yehoshua» 4 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-hinnana-b-rabbi-yehoshua» = true ∧
     (words.drop 9).take 3 = ["ואין", "מצטרף", "לרעה"]) ∧
    (counted n % 2 = 1) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  split <;> omega

end Talmud.IsparagusCombinesOnlyForTheGood
