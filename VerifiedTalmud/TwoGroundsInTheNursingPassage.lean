import VerifiedTalmud.Catalog
/-! 2:1:11. The final statement rejects each of two concerns in this discussion of nursing. Under an either-ground test the absence of an objection excludes each ground separately. A hypothetical objection could have different grounds. The positive decision here is more informative about their absence than a negative decision would be about either one. -/
namespace Talmud.TwoGroundsInTheNursingPassage
open Catalog

def words : List String := ["אֲבָל", "נָכְרִית", "מְנִיקָה", "בְנָהּ", "שֶׁלְּבַת", "יִשְׂרְאֵל.", "דִּכְתִיב", "וְהָיוּ", "מְלָכִים", "אוֹמְנַיִיךְ", "וְשָׂרוֹתֵיהֶם", "מֵינִיקוֹתַיִיךְ.", "תַּנֵּי.", "יוֹנֵק", "הַתִּינּוֹק", "וְהוֹלֵךְ", "מִן", "הַנָּכְרִית", "וּמִן", "בְּהֵמָה", "טְמֵיאָה", "וּמֵבִיאִין", "לוֹ", "חָלָב", "מִכָּל", "מָקוֹם.", "וְאֵינוֹ", "חוֹשֵׁשׁ", "לֹא", "מִשּׁוּם", "שֶׁקֶץ", "וְלֹא", "מִשּׁוּם", "טוּמְאָה."]

def objected (a b : Bool) := a || b

theorem textualCase (a b : Bool) :
    ((words.drop 21).take 5 = ["וּמֵבִיאִין", "לוֹ", "חָלָב", "מִכָּל", "מָקוֹם."] ∧
     (words.drop 31).take 3 = ["וְלֹא", "מִשּׁוּם", "טוּמְאָה."] ∧
     (words.drop 29).take 2 = ["מִשּׁוּם", "שֶׁקֶץ"]) ∧
    (objected a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    ((words.drop 13).take 2 = ["יוֹנֵק", "הַתִּינּוֹק"] ∧
     (words.drop 16).take 5 = ["מִן", "הַנָּכְרִית", "וּמִן", "בְּהֵמָה", "טְמֵיאָה"] ∧
     (words.drop 26).take 2 = ["וְאֵינוֹ", "חוֹשֵׁשׁ"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a b, f (objected a b) = a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true false).symm.trans (h false true); contradiction

end Talmud.TwoGroundsInTheNursingPassage
