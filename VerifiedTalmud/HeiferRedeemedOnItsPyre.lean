import VerifiedTalmud.Catalog
/-! 11b:6–7. The first flag marks a heifer already slaughtered on its arrangement of wood, the second Rabbi Shimon’s view. The baraita says it can never be redeemed. The flags are as before. Reish Lakish reports that Rabbi Shimon held a red heifer is redeemed even on its pyre, so the baraita cannot follow him. Rabbi Shimon here is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.HeiferRedeemedOnItsPyre
open Catalog

def paragraph6 : List String := ["אי", "רבי", "שמעון", "אימא", "סיפא", "שחטה", "על", "גבי", "מערכתה", "אין", "לה", "פדייה", "עולמית"]
def paragraph7 : List String := ["והתניא", "ר\"ש", "אומר", "פרה", "מטמאה", "טומאת", "אוכלין", "הואיל", "והיתה", "לה", "שעת", "הכושר", "ואמר", "ר\"ל", "אומר", "היה", "ר'", "שמעון", "פרה", "נפדית", "על", "גב", "מערכתה"]

def words : List String := paragraph6 ++ paragraph7
abbrev heiferRedeemable (onPyre shimonView : Bool) := !onPyre || shimonView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 2 = ["ר\"ש", "אומר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 4 = ["אין", "לה", "פדייה", "עולמית"]) ∧
    (heiferRedeemable true false = false ∧ heiferRedeemable false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 31).take 5 = ["פרה", "נפדית", "על", "גב", "מערכתה"]) ∧
    (heiferRedeemable true true = true ∧ heiferRedeemable p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HeiferRedeemedOnItsPyre
