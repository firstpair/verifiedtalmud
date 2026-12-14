import VerifiedTalmud.Catalog
/-! 58a:14–16. The first flag says the husband’s cohabitation came first, the second that the adulterer’s did. The waters test her only when the husband preceded the adulterer. Rabbi Aḥa bar Ḥanina, who brought the baraita, has no catalog entry. The first flag says her betrothed had relations with her in her father’s house, the second that they then entered the canopy. Then his cohabitation came first, and the canopy makes her drink. -/
namespace Talmud.SotaWhenTheHusbandCameFirst
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "ותסברא", "דהא", "מתרצתא", "היא", "והא", "כי", "אתא", "רבי", "אחא", "בר", "חנינא", "מדרומא", "אתא", "ואייתי", "מתניתא", "בידיה", "(במדבר", "ה,", "כ)", "מבלעדי", "אישך", "מי", "שקדמה", "שכיבת", "בעל", "לבועל", "ולא", "שקדמה", "שכיבת", "בועל", "לבעל"]
def paragraph15 : List String := ["אמר", "רמי", "בר", "חמא", "משכחת", "לה", "כגון", "שבא", "עליה", "ארוסה", "בבית", "אביה"]
def paragraph16 : List String := ["דכוותה", "גבי", "שומרת", "יבם", "שבא", "עליה", "יבם", "בבית", "חמיה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev watersEffective (husbandFirst adultererFirst : Bool) := husbandFirst && !adultererFirst
abbrev canDrinkAfterCanopy (betrothedHadRelations enteredCanopy : Bool) := betrothedHadRelations && enteredCanopy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "ותסברא"]) else
  if p = «rami-b-hama» then decide ((words.drop 33).take 5 = ["אמר", "רמי", "בר", "חמא", "משכחת"]) else
  false

theorem textualCase (h a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 23).take 5 = ["מי", "שקדמה", "שכיבת", "בעל", "לבועל"]) ∧
    (watersEffective h a = true ↔ h = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 40).take 5 = ["שבא", "עליה", "ארוסה", "בבית", "אביה"]) ∧
    (canDrinkAfterCanopy b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.SotaWhenTheHusbandCameFirst
