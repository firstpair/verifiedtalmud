import VerifiedTalmud.Catalog
/-! 48a:1–3. Rabbi holds that slaughter of the lambs consecrates the loaves, so the two sanctified loaves are unknown and there is no place to redeem the rest. The flags mark sanctification by slaughter and redemption outside. Outside the courtyard the sanctified loaves are disqualified by leaving it; inside, he brings non-sacred bread into the courtyard. The flags mark redemption outside and sanctified loaves. -/
namespace Talmud.WhereWouldHeRedeemTheLoaves
open Catalog

def paragraph1 : List String := ["והשאר", "נאכלות", "בפדיון", "אמרוה", "רבנן", "קמיה", "דרב", "חסדא", "הא", "דלא", "כרבי"]
def paragraph2 : List String := ["דאי", "רבי", "כיון", "דאמר", "שחיטה", "מקדשא", "דפריק", "להו", "היכא"]
def paragraph3 : List String := ["אי", "דפריק", "להו", "מאבראי", "כיון", "דכתיב", "לפני", "ה'", "איפסיל", "להו", "ביוצא", "אי", "גוואי", "הא", "מעייל", "חולין", "לעזרה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev redeemable (slaughterSanctifies outside : Bool) : Bool := !slaughterSanctifies
abbrev disqualifiedByExit (outside sanctified : Bool) : Bool := outside && sanctified

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["דרב", "חסדא"]) else
  if p = «rabi» then decide ((words.drop 11).take 2 = ["דאי", "רבי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 5 = ["שחיטה", "מקדשא", "דפריק", "להו", "היכא"]) ∧
    (redeemable true o = false ∧ redeemable false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 28).take 3 = ["איפסיל", "להו", "ביוצא"]) ∧
    (disqualifiedByExit true true = true ∧ disqualifiedByExit false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhereWouldHeRedeemTheLoaves
