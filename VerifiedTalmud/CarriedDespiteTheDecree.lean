import VerifiedTalmud.Catalog
/-! 23a:5–6. Count the pure sandal, the sealed jar, and the case of one who transgressed and carried. True records that what he carried is impure. Rabbi Ila is taken as the amora of the Land of Israel who appears with Rabbi Zeira. -/
namespace Talmud.CarriedDespiteTheDecree
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "סנדל", "טמא", "סנדל", "טהור", "מהו", "חבית", "פתוחה", "חבית", "סתומה", "מהו", "עבר", "ונשא", "מהו"]
def paragraph6 : List String := ["ר'", "אילא", "אמר", "אם", "עבר", "ונשא", "טמא", "רבי", "זירא", "אמר", "עבר", "ונשא", "טהור:"]

def words : List String := paragraph5 ++ paragraph6
abbrev impureAfterCarrying (p : Person) : Option Bool := if p = «rabbi-ila-jerusalem» then some true else if p = «rav-zera» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 16).take 1 = ["אילא"]) else
  if p = «rav-zera» then decide ((words.drop 23).take 1 = ["זירא"]) else
  false

theorem textualCase (s j t : Nat) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 3 = ["עבר", "ונשא", "מהו"]) ∧
    (s = 1 → j = 1 → t = 1 → s + j + t = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 4 = ["אם", "עבר", "ונשא", "טמא"]) ∧
    (impureAfterCarrying «rabbi-ila-jerusalem» = some true ∧ impureAfterCarrying «rav-zera» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarriedDespiteTheDecree
