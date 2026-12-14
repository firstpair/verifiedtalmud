import VerifiedTalmud.Catalog
/-! 82a:1. The first flag marks that the heifer is already on its pyre, the second Rabbi Shimon’s view. For him it is redeemable even there; on the other view only before. The Rabbi Shimon quoted is written as an abbreviation and is not named here. The first flag marks a red heifer, the second that it was redeemed. The heifer does not change its status. -/
namespace Talmud.HeiferDoesNotChange
open Catalog

def words : List String := ["ואמר", "ר\"ש", "בן", "לקיש", "אומר", "היה", "ר\"ש", "פרה", "נפדית", "על", "גבי", "מערכתה", "אמר", "רב", "שמן", "בר", "אבא", "אמר", "רבי", "יוחנן", "פרת", "חטאת", "אינה", "משנה"]

abbrev redeemable (onPyre shimonView : Bool) : Bool := shimonView || !onPyre
abbrev changesStatus (heifer redeemed : Bool) : Bool := !heifer && redeemed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 3 = ["בן", "לקיש", "אומר"]) else
  if p = «rav-shemen-bar-abba» then decide ((words.drop 12).take 5 = ["אמר", "רב", "שמן", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 4 = ["אמר", "רבי", "יוחנן", "פרת"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["פרה", "נפדית", "על", "גבי", "מערכתה"]) ∧
    (redeemable o s = false ↔ o = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-shemen-bar-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["פרת", "חטאת", "אינה", "משנה"]) ∧
    (changesStatus true r = false ∧ changesStatus false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HeiferDoesNotChange
