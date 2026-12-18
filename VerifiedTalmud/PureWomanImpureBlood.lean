import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 16a:18–20. The first flag marks Rabbi Yehuda HaNasi’s view, the second concern for her fixed period. Ravina explains that both hold periods are rabbinic and dispute whether the place of the source is impure. Rabban Shimon ben Gamliel (II, as in a baraita) holds the woman pure and the blood impure, since it passes through the source. If you are concerned for her period, the woman is impure too; if not, the place of the source is pure and so is the blood. -/
namespace Talmud.PureWomanImpureBlood
open Catalog

def paragraph18 : List String := ["אמר", "רבינא", "לא", "דכ\"ע", "וסתות", "דרבנן", "והכא", "במקור", "מקומו", "טמא", "קמיפלגי"]
def paragraph19 : List String := ["רשב\"ג", "סבר", "אשה", "טהורה", "ודם", "טמא", "דקאתי", "דרך", "מקור"]
def paragraph20 : List String := ["ואמר", "ליה", "רבי", "אי", "חיישת", "לוסת", "אשה", "נמי", "טמאה", "ואי", "לא", "חיישת", "לוסת", "מקור", "מקומו", "טהור", "הוא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev womanImpure (followsRebbi concernForPeriod : Bool) : Bool := followsRebbi && concernForPeriod
abbrev bloodImpure (followsRebbi concernForPeriod : Bool) : Bool := !followsRebbi || concernForPeriod

def inPassage (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 2 = ["רשב\"ג", "סבר"]) else
  if p = «rabi» then decide ((words.drop 20).take 3 = ["ואמר", "ליה", "רבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["רשב\"ג", "סבר", "אשה", "טהורה", "ודם", "טמא"]) ∧
    (womanImpure false c = false ∧ bloodImpure false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «ravina-unspecified» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 23).take 6 = ["אי", "חיישת", "לוסת", "אשה", "נמי", "טמאה"]) ∧
    (womanImpure true true = true ∧ bloodImpure true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PureWomanImpureBlood
