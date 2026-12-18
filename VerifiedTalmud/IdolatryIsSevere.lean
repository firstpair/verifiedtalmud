import VerifiedTalmud.Catalog
/-! 15a:7. The flag says whether the prohibition is idol worship. Do not bring an abomination into your house. -/
namespace Talmud.IdolatryIsSevere
open Catalog

def words : List String := ["שאני", "עבודת", "כוכבים", "דחמירא", "דכתיב", "(דברים", "ז,", "כו)", "ולא", "תביא", "תועבה", "אל", "ביתך"]

abbrev stringent2617 (idolatry : Bool) : Bool := idolatry

theorem textualCase  :
    ((words.drop 0).take 4 = ["שאני", "עבודת", "כוכבים", "דחמירא"]) ∧
    (stringent2617 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["ולא", "תביא", "תועבה", "אל", "ביתך"]) ∧
    (stringent2617 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolatryIsSevere
