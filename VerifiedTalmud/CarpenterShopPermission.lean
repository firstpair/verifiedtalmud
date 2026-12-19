import VerifiedTalmud.Catalog
/-! 32b:6. Exempt. The flag says whether permitted; liable. -/
namespace Talmud.CarpenterShopPermission
open Catalog

def words : List String := ["ת\"ר", "הנכנס", "לחנותו", "של", "נגר", "שלא", "ברשות", "ונתזה", "בקעת", "וטפחה", "על", "פניו", "ומת", "פטור", "ואם", "נכנס", "ברשות", "חייב"]

abbrev liable5304 (permitted : Bool) : Bool := permitted

theorem textualCase  :
    ((words.drop 1).take 6 = ["הנכנס", "לחנותו", "של", "נגר", "שלא", "ברשות"]) ∧
    (liable5304 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["ואם", "נכנס", "ברשות", "חייב"]) ∧
    (liable5304 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarpenterShopPermission
