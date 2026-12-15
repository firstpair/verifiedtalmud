import VerifiedTalmud.Catalog
/-! 6:4:1–3. Ten booths stood between Jerusalem and the cliff, ninety ris, at seven and a half ris to the mil; ninety ris are twelve mil. The mishna names Babylonians; Rebbi Ḥiyya bar Yosef says it was Alexandrians, who were saying: how long will you hang the calamity on us. Code 1 is the Alexandrians, 0 the Babylonians. -/
namespace Talmud.TenBoothsAndTheAlexandrians
open Catalog

def paragraph1 : List String := ["משנה:", "וְכֶבֶשׁ", "עָשׂוּ", "לוֹ", "מִפְּנֵי", "הַבַּבְלִיִּים", "שֶׁהָיוּ", "מְתַלְּשִׁים", "בִּשְׂעָרוֹ", "וְאוֹמְרִים", "לוֹ", "טֹל", "וָצֵא", "טֹל", "וָצֵא.", "יְקִּירֵי", "יְרוּשָׁלַיִם", "הָיוּ", "מְלַוִּין", "אוֹתוֹ", "עַד", "סוּכָּה", "הָרִאשׁוֹנָה.", "עֶשֶׂר", "סוּכּוֹת", "מִירוּשָׁלַיִם", "וְעַד", "צוּק", "תִּשְׁעִים", "רִיס", "שִׁבְעָה", "וּמֶחֱצָה", "לְכָל", "מִיל:", "עַל", "כָּל", "סוּכָּה", "וְסוּכָּה", "אוֹמְרִים", "לוֹ", "הֲרֵי", "מָזוֹן", "וַהֲרֵי", "מַיִם", "וּמְלַוִּין", "אוֹתוֹ", "מִסּוּכָּה", "לְסוּכָּה", "חוּץ", "מִן", "הָאַחֲרוֹן", "שֶׁבָּהֶן", "שֶׁאֵינוֹ", "מַגִּיעַ", "עִמּוֹ", "לַצּוּק", "אֶלָּא", "עוֹמֵד", "מֵרָחוֹק", "וְרוֹאֶה", "אֶת", "מַעֲשָׂיו:"]
def paragraph2 : List String := ["הלכה:", "אִית", "תַּנָּיֵי", "תַנֵּי.", "כָּבַשׁ", "גּוּפוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "כֶּבֶשׁ", "מַמָּשׁ."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף.", "אֲלֶכְסַנְדְּרִיִין", "הָיוּ", "אוֹמְרִין.", "עַד", "מָתַי", "אַתֶּם", "תּוֹלִין", "אֶת", "הַקַּלְקָלָה", "בָנוּ."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev ris (mil : Nat) : Nat := mil * 15 / 2
abbrev hairPullers (p : Person) : Nat := if p = «rav-hiyya-b-yosef» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 74).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "יוֹסֵף."]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 23).take 7 = ["עֶשֶׂר", "סוּכּוֹת", "מִירוּשָׁלַיִם", "וְעַד", "צוּק", "תִּשְׁעִים", "רִיס"]) ∧
    (ris 12 = 90) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 78).take 3 = ["אֲלֶכְסַנְדְּרִיִין", "הָיוּ", "אוֹמְרִין."]) ∧
    (hairPullers «rav-hiyya-b-yosef» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenBoothsAndTheAlexandrians
