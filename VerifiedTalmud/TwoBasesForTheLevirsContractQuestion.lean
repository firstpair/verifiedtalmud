import VerifiedTalmud.Catalog
/-! 9:4:2–3. The estate theory follows the first marriage and the alternative follows the levir. These are possible answers to the question. Keep the proposed basis fixed and interchange the two permissions. Neither theory is selected by this comparison. -/
namespace Talmud.TwoBasesForTheLevirsContractQuestion
open Catalog

def paragraph2 : List String := ["הלכה:", "שְׁנִיּוֹת", "מִדִּבְרֵי", "סוֹפְרִים", "כול׳.", "הַשְּׁנִיּוֹת", "מִדִּבְרֵי", "סוֹפְרִים", "שְׁנִיָיה", "לַבַּעַל", "וְלֹא", "שְׁנִיָיה", "לַיָּבָם", "אֲסוּרָה", "לַבַּעַל", "וּמוּתֶּרֶת", "לַיָּבָם.", "מַהוּ", "שֶׁיְּהֵא", "לָהּ", "כְּתוּבָּה", "אֶצֶל", "הַיָּבָם.", "מֵאַחַר", "שֶׁהִיא", "מוּתֶּרֶת", "לוֹ", "יֵשׁ", "לָהּ", "כְּתוּבָּה.", "אוֹ", "מֵאַחַר", "שֶׁכְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן", "וְהִיא", "אֲסוּרָה", "לוֹ", "אֵין", "לָהּ", "כְּתוּבָּה."]
def paragraph3 : List String := ["שְׁנִיָיה", "לַיָּבָם", "וְלֹא", "שְׁנִיָיה", "לַבַּעַל", "אֲסוּרָה", "לַיָּבָם", "וּמוּתֶּרֶת", "לַבַּעַל.", "מַהוּ", "שֶׁיְּהֵא", "לָהּ", "כְּתוּבָּה", "אֶצֶל", "הַיָּבָם.", "מֵאַחַר", "שֶׁהִיא", "אֲסוּרָה", "לוֹ", "אֵין", "לָהּ", "כְּתוּבָּה.", "אוֹ", "מֵאַחַר", "שֶׁכְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן", "וְהִיא", "מוּתֶּרֶת", "לוֹ", "יֵשׁ", "לָהּ", "כְּתוּבָּה."]

def words : List String := paragraph2 ++ paragraph3
abbrev contract72 (estate firstAllowed levirAllowed : Bool) := if estate then firstAllowed else levirAllowed

theorem textualCase (e : Bool) :
    ((words.drop 23).take 7 = ["מֵאַחַר", "שֶׁהִיא", "מוּתֶּרֶת", "לוֹ", "יֵשׁ", "לָהּ", "כְּתוּבָּה."] ∧
     (words.drop 30).take 13 = ["אוֹ", "מֵאַחַר", "שֶׁכְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן", "וְהִיא", "אֲסוּרָה", "לוֹ", "אֵין", "לָהּ", "כְּתוּבָּה."]) ∧
    (contract72 e false true = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 58).take 7 = ["מֵאַחַר", "שֶׁהִיא", "אֲסוּרָה", "לוֹ", "אֵין", "לָהּ", "כְּתוּבָּה."] ∧
     (words.drop 65).take 13 = ["אוֹ", "מֵאַחַר", "שֶׁכְּתוּבָּתָהּ", "עַל", "נִיכְסֵי", "בַּעֲלָהּ", "הָרִאשׁוֹן", "וְהִיא", "מוּתֶּרֶת", "לוֹ", "יֵשׁ", "לָהּ", "כְּתוּבָּה."]) ∧
    (contract72 e true false = e ∧ contract72 e true false ≠ contract72 e false true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TwoBasesForTheLevirsContractQuestion
