import VerifiedTalmud.Catalog
/-! 132a:6. The first flag marks a priestly or Levite father, the second a Levite mother. The halakha follows Rav Adda bar Ahava: her firstborn son is exempt from the five sela’im. The catalog has two entries for Rav Adda bar Ahava and the passage does not say which, so he is left unnamed. Without that exemption the ordinary redemption of five sela’im applies. -/
namespace Talmud.FemaleLeviteFirstborn
open Catalog

def words : List String := ["והלכתא", "כוותיה", "דרב", "אדא", "בר", "אהבה", "לויה", "שילדה", "בנה", "פטור", "מחמש", "סלעים"]

abbrev owesFive (fatherExempt motherLevite : Bool) : Nat := if fatherExempt || motherLevite then 0 else 5

theorem textualCase  :
    ((words.drop 6).take 6 = ["לויה", "שילדה", "בנה", "פטור", "מחמש", "סלעים"]) ∧
    (owesFive false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 6 = ["והלכתא", "כוותיה", "דרב", "אדא", "בר", "אהבה"]) ∧
    (owesFive false false = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FemaleLeviteFirstborn
