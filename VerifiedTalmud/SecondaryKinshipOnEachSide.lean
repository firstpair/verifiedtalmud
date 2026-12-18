import VerifiedTalmud.Catalog
/-! 9:4:1. Each input records a secondary prohibition for one relationship. Hold other restrictions absent. Compare the two separate tests with a joint bar triggered by either relationship. Include the unrestricted baseline. -/
namespace Talmud.SecondaryKinshipOnEachSide
open Catalog

def words : List String := ["משנה:", "שְׁנִיּוֹת", "מִדִּבְרֵי", "סוֹפְרִים", "שְׁנִיָיה", "לַבַּעַל", "וְלֹא", "שְׁנִיָיה", "לַיָּבָם", "אֲסוּרָה", "לַבַּעַל", "וּמוּתֶּרֶת", "לַיָּבָם", "שְׁנִיָיה", "לַיָּבָם", "וְלֹא", "שְׁנִיָיה", "לַבַּעַל", "אֲסוּרָה", "לַיָּבָם", "וּמוּתֶּרֶת", "לַבַּעַל.", "שְׁנִיָיה", "לָזֶה", "וְלָזֶה", "אֲסוּרָה", "לָזֶה", "וְלָזֶה.", "אֵין", "לָהּ", "לֹא", "כְתוּבָּה", "וְלֹא", "פֵירוֹת", "וְלֹא", "מְזוֹנוֹת", "וְלֹא", "בְלָאוֹת", "וְהַוְולָד", "כָּשֵׁר", "וְכוֹפִין", "אוֹתוֹ", "לְהוֹצִיא.", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט", "מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל.", "בַּת", "יִשְׂרָאֵל", "לְנָתִין", "וּלְמַמְזֵר", "וְיֵשׁ", "לָהֶן", "כְּתוּבָּה."]

abbrev allowed1852 (husband levir : Bool) := (!husband, !levir)

theorem textualCase (h l : Bool) :
    ((words.drop 4).take 9 = ["שְׁנִיָיה", "לַבַּעַל", "וְלֹא", "שְׁנִיָיה", "לַיָּבָם", "אֲסוּרָה", "לַבַּעַל", "וּמוּתֶּרֶת", "לַיָּבָם"] ∧
     (words.drop 13).take 9 = ["שְׁנִיָיה", "לַיָּבָם", "וְלֹא", "שְׁנִיָיה", "לַבַּעַל", "אֲסוּרָה", "לַיָּבָם", "וּמוּתֶּרֶת", "לַבַּעַל."]) ∧
    (allowed1852 h l ≠ allowed1852 l h ↔ h ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (h l : Bool) :
    ((words.drop 22).take 6 = ["שְׁנִיָיה", "לָזֶה", "וְלָזֶה", "אֲסוּרָה", "לָזֶה", "וְלָזֶה."]) ∧
    (allowed1852 h l = allowed1852 (h || l) (h || l) ↔ h = l) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

end Talmud.SecondaryKinshipOnEachSide
