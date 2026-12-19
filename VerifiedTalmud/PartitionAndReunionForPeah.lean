import VerifiedTalmud.Catalog
/-! 3:4:1–2. For the brothers’ field and the purchasers’ tree, contrast joint ownership with designated shares. Reuniting the field removes one separate obligation. Compare only like periods in the two histories. After renewed partnership one may supply the partner’s later share from the later harvest. The earlier pair remains separate. -/
namespace Talmud.PartitionAndReunionForPeah
open Catalog

def paragraph1 : List String := ["משנה:", "הָאַחִים", "שֶׁחָלְקוּ", "נוֹתְנִין", "שְׁתֵּי", "פֵיאוֹת.", "חָזְרוּ", "וְנִשְׁתַּתְּפוּ", "נוֹתְנִין", "פֵּיאָה", "אַחַת.", "שְׁנַיִם", "שֶׁלָּקְחוּ", "אֶת", "הֵאִילָן", "נוֹתְנִין", "פֵּיאָה", "אַחַת.", "לָקַח", "זֶה", "צְפוֹנוֹ", "וְזֶה", "דְרוֹמוֹ", "זֶה", "נוֹתֵן", "פֵּיאָה", "לְעַצְמוֹ", "וְזֶה", "נוֹתֵן", "פֵּיאָה", "לְעַצְמוֹ."]
def paragraph2 : List String := ["הלכה:", "קָצַר", "חֲצִי", "שָׂדֶה", "בְשוּתְפוּת", "וְחָלְקוּ", "אֵינוֹ", "מַפְרִישׁ", "מִשֶּׁלּוֹ", "לֹא", "בִתְחִילָּה", "וְלֹא", "בְסוֹף.", "חָזְרוּ", "וְחָלְקוּ", "וְנִשְתַּתְּפוּ", "וְקָצְרוּ", "חֲצִי", "שָׂדֶה", "בְשׁוּתְפוּת", "וְחָלְקוּ", "מַפְרִישׁ", "שֶׁבְּסוֹף", "עַל", "חֲבֵירוֹ", "שֶׁבְּסוֹף.", "אֲבָל", "לֹא", "מִשֶׁלּוֹ", "שֶׁבִּתְחִילָּה", "עַל", "חֲבֵירוֹ", "שֶׁבִּתְחִילָּה."]

def words : List String := paragraph1 ++ paragraph2
def corners (joint : Bool) : Nat := if joint then 1 else 2
def coversPartner (renewed lateSource lateTarget : Bool) := renewed && lateSource && lateTarget

theorem textualCase (j : Bool) :
    ((words.drop 1).take 5 = ["הָאַחִים", "שֶׁחָלְקוּ", "נוֹתְנִין", "שְׁתֵּי", "פֵיאוֹת."] ∧
     (words.drop 6).take 5 = ["חָזְרוּ", "וְנִשְׁתַּתְּפוּ", "נוֹתְנִין", "פֵּיאָה", "אַחַת."] ∧
     (words.drop 11).take 4 = ["שְׁנַיִם", "שֶׁלָּקְחוּ", "אֶת", "הֵאִילָן"] ∧
     (words.drop 18).take 5 = ["לָקַח", "זֶה", "צְפוֹנוֹ", "וְזֶה", "דְרוֹמוֹ"]) ∧
    ((corners j = 1 ↔ j = true) ∧ (corners j = 2 ↔ j = false)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (r t : Bool) :
    ((words.drop 32).take 5 = ["קָצַר", "חֲצִי", "שָׂדֶה", "בְשוּתְפוּת", "וְחָלְקוּ"] ∧
     (words.drop 52).take 5 = ["מַפְרִישׁ", "שֶׁבְּסוֹף", "עַל", "חֲבֵירוֹ", "שֶׁבְּסוֹף."] ∧
     (words.drop 57).take 7 = ["אֲבָל", "לֹא", "מִשֶׁלּוֹ", "שֶׁבִּתְחִילָּה", "עַל", "חֲבֵירוֹ", "שֶׁבִּתְחִילָּה."]) ∧
    ((coversPartner r t t = true ↔ r = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.PartitionAndReunionForPeah
