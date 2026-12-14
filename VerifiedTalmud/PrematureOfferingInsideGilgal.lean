import VerifiedTalmud.Catalog
/-! 114b:1–3. The first flag chooses Rabbi Shimon’s view, the second that the slaughter took place inside a site that counts as the Temple. For the Rabbis the verse turned the prohibition into a positive mitzva, so there are no lashes. Inside Gilgal counts as outside relative to Shiloh, so the baraita’s lashes concern a different site; inside the chosen site Rabbi Shimon would flog. -/
namespace Talmud.PrematureOfferingInsideGilgal
open Catalog

def paragraph1 : List String := ["מילקי", "נמי", "לילקי", "אלמה", "אמר", "רבי", "זירא", "הכתוב", "נתקו", "לעשה"]
def paragraph2 : List String := ["הני", "מילי", "לרבנן", "לרבי", "שמעון", "הכי", "נמי"]
def paragraph3 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "פנים", "דגלגל", "לגבי", "שילה", "כחוץ", "דמי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lashesForPremature (shimonView atAChosenSite : Bool) := shimonView && atAChosenSite

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 4 = ["אמר", "רבי", "זירא", "הכתוב"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 13).take 3 = ["לרבי", "שמעון", "הכי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 17).take 5 = ["רב", "נחמן", "בר", "יצחק", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 3 = ["הכתוב", "נתקו", "לעשה"]) ∧
    (lashesForPremature false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 22).take 6 = ["פנים", "דגלגל", "לגבי", "שילה", "כחוץ", "דמי"]) ∧
    (lashesForPremature true false = false ∧ lashesForPremature true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrematureOfferingInsideGilgal
