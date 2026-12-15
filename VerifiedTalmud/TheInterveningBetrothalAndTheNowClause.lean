import VerifiedTalmud.Catalog
/-! 3:1:1. Fix the intervening betrothal within thirty days and the case of an Israelite woman and a second suitor who is a priest. In the same pairing the addition of from now leaves the second betrothal uncertain. -/
namespace Talmud.TheInterveningBetrothalAndTheNowClause
open Catalog

def words : List String := ["משנה:", "הָאוֹמֵר", "לַחֲבֵירוֹ", "צֵא", "וְקַדֵּשׁ", "לִי", "אִשָּׁה", "פְלוֹנִית", "וְהָלַךְ", "וְקִידְּשָׁהּ", "לְעַצְמוֹ", "מְקוּדֶּשֶׁת.", "וְכֵן", "הָאוֹמֵר", "לָאִשָּׁה", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם", "וּבָא", "אַחֵר", "וְקִידְּשָׁהּ", "בְּתוֹךְ", "שְׁלֹשִׁים", "מְקוּדֶּשֶׁת", "לַשֵּׁינִי.", "בַּת", "יִשְׂרָאֵל", "לַכֹּהֶן", "תֹּאכַל", "בַּתְּרוּמָה.", "מֵעַכְשָׁיו", "וּלְאַחַר", "שְׁלֹשִׁים", "יוֹם", "וּבָא", "אַחֵר", "וְקִידְּשָׁהּ", "בְּתוֹךְ", "שְׁלֹשִׁים", "מְקוּדֶּשֶׁת", "וְאֵינָהּ", "מְקוּדֶּשֶׁת.", "בַּת", "יִשְׂרָאֵל", "לַכֹּהֶן", "אוֹ", "בַת", "כֹּהֵן", "לְיִשְׂרָאֵל", "לֹא", "תֹאכַל", "בַּתְּרוּמָה."]

inductive ResultKind where | second | doubtful deriving DecidableEq
open ResultKind
abbrev outcome (nowClause : Bool) := if nowClause then doubtful else second
abbrev mayEat (nowClause : Bool) := outcome nowClause = second

theorem textualCase  :
    ((words.drop 19).take 10 = ["לְאַחַר", "שְׁלֹשִׁים", "יוֹם", "וּבָא", "אַחֵר", "וְקִידְּשָׁהּ", "בְּתוֹךְ", "שְׁלֹשִׁים", "מְקוּדֶּשֶׁת", "לַשֵּׁינִי."] ∧
     (words.drop 29).take 5 = ["בַּת", "יִשְׂרָאֵל", "לַכֹּהֶן", "תֹּאכַל", "בַּתְּרוּמָה."]) ∧
    (outcome false = second ∧ mayEat false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 34).take 4 = ["מֵעַכְשָׁיו", "וּלְאַחַר", "שְׁלֹשִׁים", "יוֹם"] ∧
     (words.drop 43).take 3 = ["מְקוּדֶּשֶׁת", "וְאֵינָהּ", "מְקוּדֶּשֶׁת."] ∧
     (words.drop 53).take 3 = ["לֹא", "תֹאכַל", "בַּתְּרוּמָה."]) ∧
    ((outcome n = doubtful ∧ ¬ mayEat n) ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheInterveningBetrothalAndTheNowClause
