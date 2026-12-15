import VerifiedTalmud.Catalog
/-! 119b:1–2. The presumption for levirate marriage joins the minority of miscarriages against the majority for the market, making half and half. Males are a minority of a minority, and Rabbi Meir is concerned for a minority but not for a minority of a minority. -/
namespace Talmud.MinorityOfAMinorityRabbiMeir
open Catalog

def paragraph1 : List String := ["רישא", "חזקה", "לייבום", "ורובא", "לשוק", "וחזקה", "לא", "עדיף", "כי", "רובא", "ואייתי", "מיעוטא", "דמפילות", "סמוך", "לחזקה", "והוה", "ליה", "פלגא", "ופלגא", "לא", "תנשא", "ולא", "תתייבם"]
def paragraph2 : List String := ["סיפא", "חזקה", "לשוק", "ורובא", "לשוק", "והוי", "ליה", "זכרים", "מיעוטא", "דמיעוטא", "ומיעוטא", "דמיעוטא", "לא", "חייש", "רבי", "מאיר:"]

def words : List String := paragraph1 ++ paragraph2
abbrev halfAndHalf (presumptionYibbum majorityMarket : Bool) : Bool := presumptionYibbum && majorityMarket
abbrev concerned (meirView : Bool) (minorityLevels : Nat) : Bool := if meirView then minorityLevels ≤ 1 else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 37).take 2 = ["רבי", "מאיר:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 8 = ["והוה", "ליה", "פלגא", "ופלגא", "לא", "תנשא", "ולא", "תתייבם"]) ∧
    (halfAndHalf true true = true ∧ halfAndHalf false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 33).take 4 = ["ומיעוטא", "דמיעוטא", "לא", "חייש"]) ∧
    (concerned true 2 = false ∧ concerned true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorityOfAMinorityRabbiMeir
