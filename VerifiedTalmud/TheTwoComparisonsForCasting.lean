import VerifiedTalmud.Catalog
/-! 5:6:2. Group pouring and sprinkling separately and vary the comparison used for casting. The resulting classifications differ for casting alone. Require an act identified as sprinkling but called casting to have the same classification under both descriptions. Of the two comparisons this selects the one proposed by Rabbi Ḥananyah. -/
namespace Talmud.TheTwoComparisonsForCasting
open Catalog

def words : List String := ["הלכה:", "כָּתוּב", "אֶחָד", "אוֹמֵר", "אַךְ", "בְּכוֹר", "שׁוֹר", "אוֹ", "בְכוֹר", "כֶּשֶׂב", "אוֹ", "בְכוֹר", "עֵז", "לֹא", "תִפְדֶּה", "קוֹדֶשׁ", "הֵם", "אֶת", "דָּמָם", "תִּזְרֹק", "עַל", "הַמִּזְבֵּחַ", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "וְדַם", "זְבָחֶיךָ", "יִשָּׁפֵךְ", "עַל", "מִזְבַּח", "יְי", "אֱלֹהֶיךָ.", "אִם", "שְׁפִיכָה", "לָמָּה", "זְרִיקָה.", "וְאִם", "זְרִיקָה", "לָמָּה", "שְׁפִיכָה.", "תַּנֵּי.", "יִשָּׁפֵךְ.", "לֹא", "יַטִּיף.", "יִשָּׁפֵךְ.", "לֹא", "יַזֶּה.", "יִשָּׁפֵךְ.", "לֹא", "יִזְרוֹק.", "וּפִירֵשׁ", "בַּקַּבָּלָה.", "כֹּהֲנִים", "זוֹרְקִין", "אֵת", "הַדָּם", "מִיַּד", "הָלְוִיִּם.", "הָכֹּל", "מוֹדִין", "בִּשְׁפִיכָה", "דִי", "הָכֵין.", "בְּהַזָּיָיה", "דִי", "הָכֵן.", "[וּמַה]", "מַפְלִיגִין.", "בִּזְרִיקָה.", "רִבִּי", "מָנָא", "אָמַר.", "זְרִיקָה", "כְעֵין", "שְׁפִיכָה.", "רִבִּי", "חֲנַנְיָה", "אָמַר.", "זְרִיקָה", "כְעֵין", "הַזָּיָיה.", "אַמַר", "רִבִּי", "יוֹחָנָן", "בַּר", "מַדְיָיא.", "קִרָיָיא", "מְסַיֵיעַ", "לְרִבִּי", "חַנַנְיָה.", "כִּי", "מֵי", "נִדָּה", "לֹא", "זוֹרַק", "עָלָיו", "טָמֵא", "יִהְיָה", "וגו׳.", "הָא", "דִיי", "לָא", "קַיָים", "גַּבָּהּ", "הַזָּיָיה", "וְאָתְּ", "צְוַוח", "לָהּ", "זְרִיקָה."]

inductive Form where
 | pour | sprinkle | cast
 deriving DecidableEq
def group (asPour : Bool) : Form → Bool
 | .pour => true
 | .sprinkle => false
 | .cast => asPour

theorem textualCase (f : Form) :
    ((words.drop 69).take 6 = ["רִבִּי", "מָנָא", "אָמַר.", "זְרִיקָה", "כְעֵין", "שְׁפִיכָה."] ∧
     (words.drop 75).take 6 = ["רִבִּי", "חֲנַנְיָה", "אָמַר.", "זְרִיקָה", "כְעֵין", "הַזָּיָיה."]) ∧
    (group true f ≠ group false f ↔ f = .cast) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    ((words.drop 86).take 4 = ["קִרָיָיא", "מְסַיֵיעַ", "לְרִבִּי", "חַנַנְיָה."] ∧
     (words.drop 99).take 10 = ["הָא", "דִיי", "לָא", "קַיָים", "גַּבָּהּ", "הַזָּיָיה", "וְאָתְּ", "צְוַוח", "לָהּ", "זְרִיקָה."]) ∧
    (group a .cast = group a .sprinkle ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoComparisonsForCasting
