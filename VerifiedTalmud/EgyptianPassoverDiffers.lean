import VerifiedTalmud.Catalog
/-! 9:5:1. Asked. Seven days. -/
namespace Talmud.EgyptianPassoverDiffers
open Catalog

def words : List String := ["משנה:", "מַה", "בֵּין", "פֶּסַח", "מִצְרַיִם", "לְפֶסַח", "דּוֹרוֹת.", "פֶּסַח", "מִצְרַיִם", "מִקְחוֹ", "מִבֶּעָשׂוֹר", "וְטָעוּן", "הַזָּיָיה", "וָאֲגוּדַּת", "אֵזוֹב", "עַל", "הַמַּשְׁקוֹף", "וְעַל", "שְׁתֵּי", "הַמְּזוּזוֹת", "וְנֶאֱכָל", "בְּחִפָּזוֹן", "לַיְלָה", "אֶחָד", "וּפֶסַח", "דּוֹרוֹת", "נוֹהֵג", "כָּל", "שִׁבְעָה:"]

abbrev days4561 : Nat := 7

theorem textualCase  :
    ((words.drop 1).take 6 = ["מַה", "בֵּין", "פֶּסַח", "מִצְרַיִם", "לְפֶסַח", "דּוֹרוֹת."]) ∧
    (days4561 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["וּפֶסַח", "דּוֹרוֹת", "נוֹהֵג", "כָּל", "שִׁבְעָה:"]) ∧
    (days4561 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EgyptianPassoverDiffers
