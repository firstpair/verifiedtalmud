import VerifiedTalmud.Catalog
/-! 99b:1. The flags mark giving money, a deed and an act of possession. Land is acquired by any one of the three, so any one suffices and none fails. The flags mark a rental and that the rented object is land. Rav Ḥisda: the baraita speaks of renting land, so only a rental of land follows the modes of a land sale. -/
namespace Talmud.RentalAcquiredLikeLand
open Catalog

def words : List String := ["שקרקע", "נקנית", "בכסף", "ובשטר", "ובחזקה", "כך", "שכירות", "נקנה", "בכסף", "ובשטר", "ובחזקה", "שכירות", "מאי", "עבידתיה", "אמר", "רב", "חסדא", "שכירות", "קרקע"]

abbrev acquiredBy (money deed possession : Bool) : Bool := money || deed || possession
abbrev likeSale (rental land : Bool) : Bool := !rental || land

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 15).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["שקרקע", "נקנית", "בכסף", "ובשטר", "ובחזקה"]) ∧
    (acquiredBy m d true = true ∧ acquiredBy true false false = true ∧ acquiredBy false true false = true ∧ acquiredBy false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 14).take 5 = ["אמר", "רב", "חסדא", "שכירות", "קרקע"]) ∧
    (likeSale true true = true ∧ likeSale true false = false ∧ likeSale false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RentalAcquiredLikeLand
