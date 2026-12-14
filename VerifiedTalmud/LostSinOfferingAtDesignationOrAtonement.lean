import VerifiedTalmud.Catalog
/-! 24a:12–14. The first flag selects Rabbi’s view, the second loss at the time of atonement rather than designation. As first taught the views reverse at atonement. Rav Shimi bar Ziri has no catalog entry and is left unnamed. If the Rabbis let it graze when lost at designation, it must die when lost at atonement for all; only at designation do they differ. -/
namespace Talmud.LostSinOfferingAtDesignationOrAtonement
open Catalog

def paragraph12 : List String := ["תני", "רב", "שימי", "בר", "זירי", "קמיה", "דרב", "פפא", "אבדה", "בשעת", "הפרשה", "לרבי", "מתה", "לרבנן", "תרעה", "אבדה", "בשעת", "כפרה", "לרבנן", "מתה", "לרבי", "רועה"]
def paragraph13 : List String := ["קל", "וחומר", "ומה", "אבודה", "בשעת", "הפרשה", "דאמרי", "רבנן", "רועה", "אמר", "רבי", "מתה", "אבודה", "בשעת", "כפרה", "דלרבנן", "מתה", "לרבי", "לא", "כ\"ש"]
def paragraph14 : List String := ["אלא", "תני", "הכי", "אבודה", "בשעת", "הפרשה", "לרבי", "מתה", "לרבנן", "רועה", "בשעת", "כפרה", "דברי", "הכל", "מתה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev diesAsTaught (byRabbi atAtonement : Bool) := if atAtonement then !byRabbi else byRabbi
abbrev diesCorrected (byRabbi atAtonement : Bool) := atAtonement || byRabbi

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 7).take 1 = ["פפא"]) else
  if p = «rabi» then decide ((words.drop 11).take 1 = ["לרבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 5 = ["אבדה", "בשעת", "הפרשה", "לרבי", "מתה"]) ∧
    (diesAsTaught true false = true ∧ diesAsTaught false true = true ∧ diesAsTaught true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 52).take 5 = ["בשעת", "כפרה", "דברי", "הכל", "מתה"]) ∧
    (diesCorrected true true = true ∧ diesCorrected false true = true ∧ diesCorrected false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostSinOfferingAtDesignationOrAtonement
