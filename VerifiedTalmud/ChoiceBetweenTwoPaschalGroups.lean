import VerifiedTalmud.Catalog
/-! 8:1:1. Assume both households included her in their offerings. The first coordinate represents the husband’s group and the second the father’s group. Specialize the guardians case to two. Compare the number of available groups with the historical rule concerning two joint owners. -/
namespace Talmud.ChoiceBetweenTwoPaschalGroups
open Catalog

def words : List String := ["משנה:", "הָאִשָּׁה", "בִּזְמַן", "שֶׁהִיא", "בְּבֵית", "בַּעְלָהּ", "שָׁחַט", "עָלֶיהָ", "בַּעְלָהּ", "וְשָׁחַט", "עָלֶיהָ", "אָבִיהָ", "תֹּאכַל", "מִשֶּׁל", "בַּעְלָהּ.", "הָלְכָה", "רֶגֶל", "הָרִאשׁוֹן", "לַעֲשׂוֹת", "בְּבֵית", "אָבִיהָ", "שָׁחַט", "עָלֶיהָ", "אָבִיהָ", "וְשָׁחַט", "עָלֶיהָ", "בַּעְלָהּ", "תֹּאכַל", "מִמָּקוֹם", "שֶׁהִיא", "רוֹצָה.", "יָתוֹם", "שֶׁשָּׁחֲטוּ", "עָלָיו", "אֶפִּיטְרוֹפִּין", "יֹאכַל", "מִמָּקוֹם", "שֶׁהוּא", "רוֹצֶה.", "עֶבֶד", "שֶׁל", "שְׁנֵי", "שׁוּתָפִין", "לֹא", "יֹאכַל", "מִשֶּׁל", "שְׁנֵיהֶם.", "חֶצְיוֹ", "עֶבֶד", "וְחֶצְיוֹ", "בֶן", "חוֹרִין", "לֹא", "יֹאכַל", "מִשֶּׁל", "רַבּוֹ:"]

abbrev options1162 (firstVisit : Bool) := (true,firstVisit)
abbrev choices1162 (a b : Bool) := (if a then 1 else 0) + (if b then 1 else 0)

theorem textualCase (v : Bool) :
    ((words.drop 1).take 14 = ["הָאִשָּׁה", "בִּזְמַן", "שֶׁהִיא", "בְּבֵית", "בַּעְלָהּ", "שָׁחַט", "עָלֶיהָ", "בַּעְלָהּ", "וְשָׁחַט", "עָלֶיהָ", "אָבִיהָ", "תֹּאכַל", "מִשֶּׁל", "בַּעְלָהּ."] ∧
     (words.drop 15).take 16 = ["הָלְכָה", "רֶגֶל", "הָרִאשׁוֹן", "לַעֲשׂוֹת", "בְּבֵית", "אָבִיהָ", "שָׁחַט", "עָלֶיהָ", "אָבִיהָ", "וְשָׁחַט", "עָלֶיהָ", "בַּעְלָהּ", "תֹּאכַל", "מִמָּקוֹם", "שֶׁהִיא", "רוֹצָה."]) ∧
    ((options1162 v).1 = true ∧ (choices1162 (options1162 v).1 (options1162 v).2 = 2 ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    ((words.drop 31).take 16 = ["יָתוֹם", "שֶׁשָּׁחֲטוּ", "עָלָיו", "אֶפִּיטְרוֹפִּין", "יֹאכַל", "מִמָּקוֹם", "שֶׁהוּא", "רוֹצֶה.", "עֶבֶד", "שֶׁל", "שְׁנֵי", "שׁוּתָפִין", "לֹא", "יֹאכַל", "מִשֶּׁל", "שְׁנֵיהֶם."]) ∧
    (choices1162 true true = 2 ∧ choices1162 false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChoiceBetweenTwoPaschalGroups
