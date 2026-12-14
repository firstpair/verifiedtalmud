import VerifiedTalmud.Catalog
/-! 17:1:1–2. The first flag marks the door of an implement rather than of a house, the second a door prepared for use before the Sabbath. A door of an implement may be taken even if it came off on the Sabbath. The door of a house may not be moved even if it was detached on Friday, because it is not among things prepared for use. -/
namespace Talmud.DoorsOfVesselsAndOfTheHouse
open Catalog

def paragraph1 : List String := ["משנה:", "כָּל", "הַכֵּלִים", "נִיטָּלִין", "בַּשַּׁבָּת", "וְדַלְתוֹתֵיהֶן", "עִמָּהֶן", "אַף", "עַל", "פִּי", "שֶׁנִּתְפָּרְקוּ", "בַּשַּׁבָּת", "וְאֵינָן", "דּוֹמִין", "לְדַלְתוֹת", "הַבַּיִת", "לְפִי", "שֶׁאֵינָן", "מִן", "הַמּוּכָן:"]
def paragraph2 : List String := ["הלכה:", "כָּל", "הַכֵּלִים", "נִיטָּלִין", "בַּשַּׁבָּת", "כול׳.", "דַּלְתוֹת", "הַבַּיִת", "דְּרוּבָה", "וְדַלְתּוֹת", "הַכֵּלִים", "דְּרוֹבָן.", "דַּלְתוֹת", "הַבַּיִת", "דְּרוּבָה.", "שֶׁאַף", "עַל", "פִּי", "שֶׁנִּתְפָּרְקוּ", "מֵעֶרֶב", "שַׁבָּת", "אָסוּר", "לְטַלְטְלָן", "בַּשַּׁבָּת.", "דַּלְתוֹת", "הַכֵּלִים", "דְּרוּבָה", "שֶׁאַף", "עַל", "פִּי", "שֶׁנִּתְפָּרְקוּ", "בַּשַּׁבָּת", "נִיטָּלִין", "בַּשַּׁבָּת."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayMove (ofImplement prepared : Bool) : Bool := ofImplement || prepared

theorem textualCase (p : Bool) :
    ((words.drop 7).take 5 = ["אַף", "עַל", "פִּי", "שֶׁנִּתְפָּרְקוּ", "בַּשַּׁבָּת"]) ∧
    (mayMove true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (o : Bool) :
    ((words.drop 35).take 8 = ["שֶׁאַף", "עַל", "פִּי", "שֶׁנִּתְפָּרְקוּ", "מֵעֶרֶב", "שַׁבָּת", "אָסוּר", "לְטַלְטְלָן"]) ∧
    (mayMove false false = false ∧ mayMove o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.DoorsOfVesselsAndOfTheHouse
