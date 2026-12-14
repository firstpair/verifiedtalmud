import VerifiedTalmud.Catalog
/-! 2:1:2. Within the proposed reading, mark ownership by the speaker and restriction of another person. Test only the affirmative example involving another person. Exchange the speaker and the other person in both roles. Neither orientation represents a ruling on every possible vow. -/
namespace Talmud.VowOwnershipScope
open Catalog

def words : List String := ["הלכה:", "אֵילּוּ", "נְדָרִים", "מוּתָּרִין", "כול׳.", "לַיי.", "אֵין", "אָדָם", "אוֹסֵר", "עָלָיו", "דָּבָר", "אֶלָּא", "שֶׁהוּא", "לַיי.", "תַּנֵּי", "דְבֵית", "רַב", "פְּלִיג.", "מְנַיִין", "לִנְדָרִים", "שֶׁהֵן", "מוּתָּרִין", "לָךְ", "מִן", "הַשָּׁמַיִם", "וּבְנֵי", "אָדָם", "נוֹהֲגִין", "בָּהֶן", "בְּאִיסּוּר", "שֶׁלֹּא", "תְהֵא", "נוֹדֵר", "וּמְבַטֵּל.", "תַּלְמוּד", "לוֹמַר", "לֹא", "יַחֵל", "דְּבָרוֹ.", "שֶׁלֹּא", "יַעֲשֶׂה", "דְבָרָיו", "חוּלִין.", "הֲווֹן", "בָּעֵיי", "מֵימַר.", "כְּגוֹן", "הַקָּרְבָּן", "בִּשְׁבוּעָה.", "הָא", "בִשְׁאָר", "כָּל", "הַדְּבָרִים", "לֹא.", "אָתָא", "מֵימַר", "לָךְ.", "אֲפִילוּ", "בִשְׁאָר", "כָּל", "הַדְּבָרִים.", "לֶאְסוֹר", "אִסָּר", "עַל", "נַפְשׁוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "עַל", "נַפְשׁוֹ", "לֹא", "עַל", "אֲחֵרִים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֲפִילוּ", "עַל", "אֲחֵרִים.", "הֲווֹן", "בָּעֵי", "מֵימַר.", "מָאן", "דָּמַר.", "עַל", "נַפְשׁוֹ", "לֹא", "עַל", "אֲחֵרִים.", "לוֹסַר", "נְכָסָיו", "שֶׁל", "אֲחֵרִים.", "וּמָאן", "דָּמַר.", "אֲפִילוּ", "עַל", "אֲחֵרִים.", "לוֹסַר", "נְכָסָיו", "עַל", "אֲחֵרִים.", "הָא", "נִיכְסֵי", "אֲחֵרִים", "עָלָיו", "לֹא."]

abbrev scope (own other : Bool) := own && other

theorem textualCase (own : Bool) :
    ((words.drop 89).take 4 = ["לוֹסַר", "נְכָסָיו", "שֶׁל", "אֲחֵרִים."] ∧
     (words.drop 98).take 4 = ["לוֹסַר", "נְכָסָיו", "עַל", "אֲחֵרִים."]) ∧
    (scope own true ≠ scope false own ↔ own = true) := by
  refine ⟨by decide, ?_⟩
  cases own <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 102).take 5 = ["הָא", "נִיכְסֵי", "אֲחֵרִים", "עָלָיו", "לֹא."]) ∧
    (scope a b = true → scope (!a) (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VowOwnershipScope
