import VerifiedTalmud.Catalog
/-! 3:6:1–2. Each week has seven days. Shavuot and Rosh Hashanah each have two attested readings. Rabbi Yaakov bar Aḥa’s remark on the sacrifices follows; Rabbi Yasa, whom he cites, is not modeled. -/
namespace Talmud.FestivalReadingsAndSacrifices
open Catalog

def paragraph1 : List String := ["משנה:", "בַּפֶּסַח", "קוֹרִין", "בְּפָרָשַׁת", "מוֹעֲדוֹת", "שֶׁבְּתוֹרַת", "כֹּהֲנִים.", "בָּעֲצֶרֶת", "שִׁבְעָה", "שָׁבוּעוֹת.", "בְּרֹאשׁ", "הַשָּׁנָה", "בַּחֹדֶשׁ", "הַשְּׁבִיעִי.", "בְּיוֹם", "הַכִּפּוּרִים", "אַחֲרֵי", "מוֹת.", "בְּיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "קוֹרִין", "בְּפָרָשַׁת", "מוֹעֲדוֹת", "שֶׁבְּתוֹרַת", "כֹּהֲנִים", "וּשְׁאָר", "כָּל", "יְמוֹת", "הֶחָג", "קוֹרִין", "בְּקָרְבְּנוֹת", "הֶחָג:"]
def paragraph2 : List String := ["הלכה:", "וּבָעֲצֶרֶת", "שִׁבְעָה", "שָׁבוּעוֹת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בַּחוֹדֶשׁ", "הַשְּׁלִישִׁי.", "וּבְרֹאשׁ", "הַשָּׁנָה", "וּבַחוֹדֶשׁ", "הַשְּׁבִיעִי.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "וַיי", "פָּקַד", "אֶת", "שָׂרָה.", "בְּיוֹם", "הַכִּפּוּרִים", "אַחֲרֵי", "מוֹת.", "וּבְיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "קוֹרִין", "בְּפָרָשַׁת", "מוֹעֲדוֹת", "שֶׁבְּתוֹרַת", "כֹּהֲנִים", "וּשְׁאָר", "כָּל", "יְמוֹת", "הֶחָג", "קוֹרִין", "בְּקָרְבְּנוֹת", "הֶחָג.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יָסָא.", "לְלַמְּדָךְ", "שֶׁאֵין", "הָעוֹלָם", "עוֹמֵד", "אֶלָּא", "עַל", "הַקָּרְבָּנוֹת."]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 76).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 7).take 2 = ["בָּעֲצֶרֶת", "שִׁבְעָה"]) ∧
    (w = 7 → w * 7 = 49) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (x y : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 39).take 2 = ["אִית", "תַּנָּיֵי"]) ∧
    (x = 2 → y = 2 → x + y = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FestivalReadingsAndSacrifices
