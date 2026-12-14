import VerifiedTalmud.Catalog
/-! 75a:8–10. The first flag says it was roasted on coals, the second follows Rebbi. For Rebbi coals are fire. In the laws of leprosy a burn from coals counts only because “a burn, a burn” includes it; without that inclusion coals would not be fire. -/
namespace Talmud.CoalsAsFireForRoasting
open Catalog

def paragraph8 : List String := ["ת\"ר", "חתכו", "ונתנו", "על", "גבי", "גחלים", "רבי", "אומר", "אומר", "אני", "שזה", "צלי", "אש", "רמי", "ליה", "רב", "אחדבוי", "בר", "אמי", "לרב", "חסדא", "מי", "אמר", "רבי", "גחלים", "אש", "נינהו"]
def paragraph9 : List String := ["ורמינהו", "(ויקרא", "יג,", "כד)", "מכות", "אש", "אין", "לי", "אלא", "שנכוה", "באש", "נכוה", "בגחלת", "ברמץ", "בסיד", "רותח", "בגפסיס", "רותח", "וכל", "דבר", "הבא", "מן", "האור", "לאיתויי", "חמי", "האור", "מניין", "ת\"ל", "מכוה", "מכוה", "ריבה"]
def paragraph10 : List String := ["טעמא", "דרבי", "רחמנא", "מכוה", "מכוה", "הא", "לא", "רבי", "רחמנא", "מכוה", "מכוה", "גחלים", "לאו", "אש", "נינהו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev roastedInFire (onCoals rebbi : Bool) : Bool := !onCoals || rebbi
abbrev burnCounts (fromCoals included : Bool) : Bool := !fromCoals || included

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 2 = ["רבי", "אומר"]) else
  if p = «rav-achadvoi-b-ami» then decide ((words.drop 15).take 4 = ["רב", "אחדבוי", "בר", "אמי"]) else
  if p = «rav-chisda» then decide ((words.drop 19).take 2 = ["לרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 6).take 7 = ["רבי", "אומר", "אומר", "אני", "שזה", "צלי", "אש"]) ∧
    (roastedInFire true true = true ∧ roastedInFire false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-achadvoi-b-ami» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 63).take 10 = ["הא", "לא", "רבי", "רחמנא", "מכוה", "מכוה", "גחלים", "לאו", "אש", "נינהו"]) ∧
    (burnCounts true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CoalsAsFireForRoasting
