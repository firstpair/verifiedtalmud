import VerifiedTalmud.Catalog
/-! 62a:8–9. The first flag marks that a goat is called sa’ir, the second that a demon is also called sa’ir; with both a goat could be exchanged with a demon, so a lamb was chosen. Abaye’s mother is not in the catalog and is left unnamed. Before, she rattled a nut in a copper basin (one protection); after, she made a window for him and placed her hand on his head (two). The daughter of Rav Ḥisda is not in the catalog; Rav Ḥisda is named through her. -/
namespace Talmud.GuardedOnTheWayToTheBathroom
open Catalog

def paragraph8 : List String := ["אביי", "מרביא", "ליה", "[אמיה]", "אמרא", "למיעל", "בהדיה", "לבית", "הכסא", "ולרביא", "ליה", "גדיא", "שעיר", "בשעיר", "מיחלף"]
def paragraph9 : List String := ["רבא", "מקמי", "דהוי", "רישא", "מקרקשא", "ליה", "בת", "רב", "חסדא", "אמגוזא", "בלקנא", "בתר", "דמלך", "עבדא", "ליה", "כוותא", "ומנחא", "ליה", "ידא", "ארישיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev lambChosen (goatIsSair demonIsSair : Bool) := goatIsSair && demonIsSair
abbrev protections (becameHead : Bool) : Nat := if becameHead then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "מרביא"]) else
  if p = «rava» then decide ((words.drop 15).take 2 = ["רבא", "מקמי"]) else
  if p = «rav-chisda» then decide ((words.drop 21).take 3 = ["בת", "רב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 12).take 3 = ["שעיר", "בשעיר", "מיחלף"]) ∧
    (lambChosen true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 26).take 9 = ["בתר", "דמלך", "עבדא", "ליה", "כוותא", "ומנחא", "ליה", "ידא", "ארישיה"]) ∧
    (protections true = protections false + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuardedOnTheWayToTheBathroom
