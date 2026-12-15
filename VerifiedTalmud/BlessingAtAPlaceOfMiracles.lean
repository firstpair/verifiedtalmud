import VerifiedTalmud.Catalog
/-! 9:1:1–2. The flags mark a miracle for Israel as a whole and seeing its place. There one says “Blessed … who did miracles for our fathers in this place”. The Halakhah: the Mishnah speaks of miracles of Israel; for miracles of individuals no blessing is required. -/
namespace Talmud.BlessingAtAPlaceOfMiracles
open Catalog

def paragraph1 : List String := ["משנה:", "הָרוֹאֶה", "מָקוֹם", "שֶׁנַּעֲשׂוּ", "בוֹ", "נִסִּים", "לְיִשְׂרָאֵל", "אוֹמֵר", "בָּרוּךְ", "שֶׁעָשָׂה", "נִסִּים", "לַאֲבוֹתֵינוּ", "בַּמָּקוֹם", "הַזֶּה.", "מָקוֹם", "שֶׁנֶּעֱקְרָה", "מִמֶּנּוּ", "עֲבוֹדָה", "זָרָה", "אוֹמֵר", "בָּרוּךְ", "שֶׁעָקַר", "עֲבוֹדָה", "זָרָה", "מֵאַרְצֵנוּ."]
def paragraph2 : List String := ["הלכה:", "מַתְנִיתִין", "בְּנִסֵּי", "יִשְׂרָאֵל.", "אֲבָל", "בְּנִסֵּי", "יְחִידִי", "שֶׁנַּעֲשׂוּ", "לוֹ", "אֵינוֹ", "צָרִיךְ", "לְבָרֵךְ."]

def words : List String := paragraph1 ++ paragraph2
abbrev mustBless (communal atPlace : Bool) : Bool := communal && atPlace

theorem textualCase (c : Bool) :
    ((words.drop 7).take 6 = ["אוֹמֵר", "בָּרוּךְ", "שֶׁעָשָׂה", "נִסִּים", "לַאֲבוֹתֵינוּ", "בַּמָּקוֹם"]) ∧
    (mustBless true true = true ∧ mustBless c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 29).take 7 = ["אֲבָל", "בְּנִסֵּי", "יְחִידִי", "שֶׁנַּעֲשׂוּ", "לוֹ", "אֵינוֹ", "צָרִיךְ"]) ∧
    (mustBless false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.BlessingAtAPlaceOfMiracles
