import VerifiedTalmud.Catalog
/-! 88a:13. Twice weekly. The flag says whether liquid. -/
namespace Talmud.ShopkeeperWipesMeasures
open Catalog

def words : List String := ["חנווני", "מקנח", "מדותיו", "פעמים", "בשבת", "וממחה", "משקלותיו", "פעם", "אחת", "בשבת", "ומקנח", "מאזנים", "על", "כל", "משקל", "ומשקל", "אמר", "רשב\"ג", "במה", "דברים", "אמורים", "בלח", "אבל", "ביבש", "אינו", "צריך"]

abbrev wipe4717 (liquid : Bool) : Bool := liquid

theorem textualCase  :
    ((words.drop 0).take 5 = ["חנווני", "מקנח", "מדותיו", "פעמים", "בשבת"]) ∧
    (wipe4717 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["בלח", "אבל", "ביבש", "אינו", "צריך"]) ∧
    (wipe4717 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShopkeeperWipesMeasures
