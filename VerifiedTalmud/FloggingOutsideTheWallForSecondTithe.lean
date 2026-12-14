import VerifiedTalmud.Catalog
/-! 8:3:8. The first flag says the produce is pure second tithe, the second that it entered Jerusalem and left again. If anointing with tithe oil were clearly eating, one would be flogged for it outside the walls; but flogging outside the walls applies only to pure second tithe, so other produce never brings it. Rebbi Yose ben Ḥanina says one is flogged outside the walls only for pure second tithe that entered Jerusalem and left. -/
namespace Talmud.FloggingOutsideTheWallForSecondTithe
open Catalog

def words : List String := ["וְאִית", "דְּבָעֵי", "מִישְׁמְעִינָהּ", "מִן", "הָדָא.", "לֹא", "תוּכַל", "לֶאֱכוֹל", "בִּשְׁעָרֶיךָ", "וגו׳.", "תִּירוֹשְׁךָ", "זֶה", "הַיַּיִן.", "יִצְהָרֶךָ", "זוֹ", "סִיכָה.", "וְהַתּוֹרָה", "קָרָאת", "אוֹתוֹ", "אֲכִילָה.", "וְאֵינוֹ", "מְחוּוָר.", "אִין", "תֵּימַר.", "מְחוּוָר", "הוּא.", "יִלְקוּ", "עָלָיו", "חוּץ", "לַחוֹמַה.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה.", "אֵין", "לוֹקִין", "חוּץ", "לַחוֹמַה", "אֶלָּא", "עַל", "מַעֲשֵׂר", "שֵׁינִי", "טָהוֹר", "שֶׁנִּכְנַס", "לִירוּשָׁלִַם", "וְיָצָא.", "וּמִנַּיִין", "שֶׁאֵינוֹ", "מְחוּוָר.", "כְּהָדָא", "דְתַנֵּי.", "בַּשַּׁבָּת", "בֵּין", "סִיכָה", "שֶׁהִיא", "שֶׁלַּתַּעֲנוּג.", "גָרַשׂ", "בְּהִילְכָתָא", "קַדְמִיָיתָא."]

abbrev flogged (pureSecondTithe enteredAndLeft : Bool) : Bool := pureSecondTithe && enteredAndLeft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 31).take 4 = ["רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 26).take 4 = ["יִלְקוּ", "עָלָיו", "חוּץ", "לַחוֹמַה."]) ∧
    (flogged false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 39).take 8 = ["אֶלָּא", "עַל", "מַעֲשֵׂר", "שֵׁינִי", "טָהוֹר", "שֶׁנִּכְנַס", "לִירוּשָׁלִַם", "וְיָצָא."]) ∧
    (flogged true true = true ∧ flogged true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FloggingOutsideTheWallForSecondTithe
