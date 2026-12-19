import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4:3:1. For ordinary reconsideration the mishnah admits both directions in a civil suit. In a capital case it admits reopening for the accused. Use the qualification reported in Rebbi Yose’s name as a separate test for an admitted error. A change occurs only in the otherwise excluded direction of a capital case. -/
namespace Talmud.ReopeningADecision
open Catalog

def words : List String := ["משנה:", "דִּינֵי", "מָמוֹנוֹת", "מַחֲזִירִין", "בֵּין", "לִזְכוּת", "בֵּין", "לְחוֹבָה.", "דִּינֵי", "נְפָשׁוֹת", "מַחֲזִירִין", "לִזְכוּת", "וְאֵין", "מַחֲזִירִין", "לְחוֹבָה."]

def context4s3p2 : List String := ["הלכה:", "דִּינֵי", "מָמוֹנוֹת", "מַחֲזִירִין", "בֵּין", "לִזְכוּת", "בֵּין", "לְחוֹבָה", "כול׳.", "הֲרֵי", "שֶׁיָּצָא", "מִבֵּית", "דִּין", "זַכַּאי", "וּמָצְאוּ", "לוֹ", "חוֹבָה.", "שׁוֹמֵעַ", "אֲנִי", "שֶׁיַּחֲזִירוּהוּ.", "תַּלְמוּד", "לוֹמַר", "צַדִּיק", "אַל", "תַּהֲרוֹג.", "הֲרֵי", "שֶׁיָּצָא", "מִבֵּית", "דִּין", "חַיָיב", "וּמָצְאוּ", "לוֹ", "זְכוּת.", "שׁוֹמֵעַ", "אֲנִי", "שֶׁלֹּא", "יַחֲזִירוּהוּ.", "תַּלְמוּד", "לוֹמַר", "וְנָקִי", "אַל", "תַּהֲרוֹג.", "יָכוֹל", "אִם", "צָדַק", "בְּדִינָךְ", "יִצְדַּק", "בְּדִינִי.", "תַּלְמוּד", "לוֹמַר", "כִּי", "לֹא", "אַצְדִּיק", "רָשָׁע.", "אָמַר", "רִבִּי", "יִצְחָק.", "אָמַר", "לִי", "רִבִּי", "יוֹסֵי.", "לֹא", "שַׁנְיָיא", "אֶלָּא", "אֲפִילוּ", "נִזְדַּכֶּה", "בְטָעוּת", "מַחֲזִירִין", "אוֹתוֹ."]
def reopen (civil inFavor : Bool) := civil || inFavor
def qualified (civil inFavor mistaken : Bool) := reopen civil inFavor || mistaken
def inPassage (p : Person) : Bool :=
  if p = «yose-mistaken-acquittal» then decide ((context4s3p2.drop 57).take 4 = ["אָמַר", "לִי", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (favor : Bool) :
    ((words.drop 1).take 7 = ["דִּינֵי", "מָמוֹנוֹת", "מַחֲזִירִין", "בֵּין", "לִזְכוּת", "בֵּין", "לְחוֹבָה."] ∧
     (words.drop 8).take 4 = ["דִּינֵי", "נְפָשׁוֹת", "מַחֲזִירִין", "לִזְכוּת"]) ∧
    (reopen true favor = true ∧ reopen false favor = favor) := by
  refine ⟨by decide, ?_⟩
  cases favor <;> decide

theorem consequence (civil favor : Bool) :
    (inPassage «yose-mistaken-acquittal» = true ∧
     (words.drop 12).take 3 = ["וְאֵין", "מַחֲזִירִין", "לְחוֹבָה."]) ∧
    (((context4s3p2.drop 64).take 5 = ["אֲפִילוּ", "נִזְדַּכֶּה", "בְטָעוּת", "מַחֲזִירִין", "אוֹתוֹ."]) ∧ (qualified civil favor true ≠ reopen civil favor ↔ civil = false ∧ favor = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases civil <;> cases favor <;> decide

end Talmud.ReopeningADecision
