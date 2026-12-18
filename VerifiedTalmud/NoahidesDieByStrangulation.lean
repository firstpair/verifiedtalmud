import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 71b:16–17. The flag marks Rabbi Shimon’s view. The Rabbis hold the sword more severe; Rabbi Shimon holds strangulation more severe. Deaths are coded 0 strangulation, 1 the sword. Rabbi Shimon follows the school of Menashe: every death said of Noahides is strangulation, whatever death another view would assign. -/
namespace Talmud.NoahidesDieByStrangulation
open Catalog

def paragraph16 : List String := ["הניחא", "לרבנן", "דאמרי", "סייף", "חמור", "אלא", "לרבי", "שמעון", "דאמר", "חנק", "חמור", "מאי", "איכא", "למימר"]
def paragraph17 : List String := ["רבי", "שמעון", "סבר", "לה", "כתנא", "דבי", "מנשה", "דאמר", "כל", "מיתה", "האמורה", "לבני", "נח", "אינה", "אלא", "חנק"]

def words : List String := paragraph16 ++ paragraph17
abbrev swordMoreSevere (shimonView : Bool) : Bool := !shimonView
abbrev noahideDeath (menasheView : Bool) (stated : Nat) : Nat := if menasheView then 0 else stated

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["לרבי", "שמעון", "דאמר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «school-of-menashe-sanhedrin» then decide ((paragraph17.drop 5).take 2 = ["דבי", "מנשה"]) else
  false

theorem textualCase  :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 6 = ["אלא", "לרבי", "שמעון", "דאמר", "חנק", "חמור"]) ∧
    (swordMoreSevere false = true ∧ swordMoreSevere true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    (participant «school-of-menashe-sanhedrin» = true) ∧
    ((inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 8 = ["כל", "מיתה", "האמורה", "לבני", "נח", "אינה", "אלא", "חנק"]) ∧
    (noahideDeath true d = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [noahideDeath]

end Talmud.NoahidesDieByStrangulation
