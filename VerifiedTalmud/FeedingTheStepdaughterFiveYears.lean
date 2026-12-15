import VerifiedTalmud.Catalog
/-! 12:2:1. The number is the years requested and the flag marks that the wife remains with him. The clever wrote: on condition that I feed your daughter five years as long as you are with me, so the obligation never exceeds five years and lapses when she leaves. The flags mark that she is like a creditor and that she is his own daughter. His own daughters are fed from free property; the stepdaughter, like a creditor, is fed even from encumbered property. -/
namespace Talmud.FeedingTheStepdaughterFiveYears
open Catalog

def words : List String := ["משנה:", "נִיסֵּית", "הַבַּת", "הַבַּעַל", "חַיָיב", "בִּמְזוֹנוֹתֶיהָ", "וְ[הֵן]", "נוֹתְנִין", "לָהּ", "דְּמֵי", "מְזוֹנוֹת.", "מֵתוּ", "בְּנוֹתֵיהֶן", "נִזּוֹנוֹת", "מִנְּכָסִים", "בְּנֵי", "חוֹרִין", "וְהִיא", "נִזּוֹנֶת", "מִנְּכָסִים", "מְשׁוּעְבָּדִים", "מִפְּנֵי", "שֶׁהִיא", "כְבַעֲלַת", "חוֹב.", "הַפִּיקְחִים", "הָיוּ", "כוֹתְבִין", "עַל", "מְנָת", "שֶׁאָזוּן", "אֶת", "בִּתֵּךְ", "חָמֵשׁ", "שָׁנִים", "כָּל", "זְמַן", "שֶׁאַתְּ", "עִמִּי."]

abbrev owed (years : Nat) (withMe : Bool) : Nat := if withMe then min years 5 else 0
abbrev fromEncumbered (isCreditor ownDaughter : Bool) : Bool := isCreditor && !ownDaughter

theorem textualCase (y : Nat) :
    ((words.drop 28).take 10 = ["עַל", "מְנָת", "שֶׁאָזוּן", "אֶת", "בִּתֵּךְ", "חָמֵשׁ", "שָׁנִים", "כָּל", "זְמַן", "שֶׁאַתְּ"]) ∧
    (owed y true ≤ 5 ∧ owed y false = 0 ∧ owed 3 true = 3) := by
  refine ⟨by decide, ?_⟩
  simp [owed] <;> omega

theorem consequence (c : Bool) :
    ((words.drop 17).take 7 = ["וְהִיא", "נִזּוֹנֶת", "מִנְּכָסִים", "מְשׁוּעְבָּדִים", "מִפְּנֵי", "שֶׁהִיא", "כְבַעֲלַת"]) ∧
    (fromEncumbered true false = true ∧ fromEncumbered c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FeedingTheStepdaughterFiveYears
