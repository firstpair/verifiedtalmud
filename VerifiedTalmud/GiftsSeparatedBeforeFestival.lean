import VerifiedTalmud.Catalog
/-! 1:8:1–2. A true flag means they were separated before the festival. The flags record gifts separated before the festival and carried by themselves. -/
namespace Talmud.GiftsSeparatedBeforeFestival
open Catalog

def paragraph1 : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "מוֹלִיכִין", "חַלָּה", "וּמַתָּנוֹת", "לַכֹּהֵן", "בְּיוֹם", "טוֹב", "בֵּין", "שֶׁהוּרְמוּ", "מֵאֶמֶשׁ", "בֵּין", "שֶׁהוּרְמוּ", "מֵהַיּוֹם.", "וּבֵית", "הִלֵּל", "מַתִּירִין.", "אָמְרוּ", "לָהֶם", "בֵּית", "שַׁמַּאי", "גְּזֵירָה", "שָׁוָה", "חַלָּה", "וּמַתָּנוֹת", "מַתָּנָה", "לַכֹּהֵן", "וּתְרוּמָה", "מַתָּנָה", "לַכֹּהֵן", "כְּשֵׁם", "שֶׁאֵין", "מוֹלִיכִין", "אֶת", "הַתְּרוּמָה", "כָּךְ", "לֹא", "יוֹלִיכוּ", "אֶת", "הַמַּתָּנוֹת.", "אָמְרוּ", "לָהֶם", "בֵּית", "הִלֵּל", "לֹא.", "אִם", "אֲמַרְתֶּם", "בַּתְּרוּמָה", "שֶׁאֵינוֹ", "זַכַּאי", "בַּהֲרָמָתָהּ", "תֹּאמְרוּ", "בַּמַּתָּנוֹת", "שֶׁזַּכַּאי", "בַּהֲרָמָתָן:"]
def paragraph2 : List String := ["הלכה:", "תַּנֵּי.", "אָמַר", "רִבִּי", "יוּדָה.", "לֹא", "נֶחְלְקוּ", "בֵית", "שַׁמַּי", "וּבֵית", "הִלֵּל.", "שֶׁמּוֹלִיכִין", "אֶת", "הַמַּתָּנוֹת", "שֶׁהוּרְמוּ", "בַיּוֹם", "טוֹב.", "וְאֶת", "הַמַּתָּנוֹת", "שֶׁהוּרְמוּ", "מֵעֶרֶב", "יּוֹם", "טוֹב", "עִם", "הַמַּתָּנוֹת", "שֶׁהוּרְמוּ", "בַיּוֹם", "טוֹב.", "עַל", "מַה", "נֶחְלְקוּ.", "עַל", "הַמַּתָּנוֹת", "שֶׁהוּרְמוּ", "מֵעֶרֶב", "יּוֹם", "טוֹב", "לְעַצְמָן.", "שֶׁבֵּית", "שַׁמַּי", "אוֹסְרִין.", "וּבֵית", "הִלֵּל", "מַתִּירִין."]

def words : List String := paragraph1 ++ paragraph2
abbrev shammaiForbids (fromEve : Bool) := fromEve || !fromEve
abbrev disputed (fromEve alone : Bool) := fromEve && alone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 62).take 1 = ["יוּדָה."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["בֵּין", "שֶׁהוּרְמוּ", "מֵאֶמֶשׁ", "בֵּין", "שֶׁהוּרְמוּ"]) ∧
    (shammaiForbids e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 89).take 6 = ["עַל", "הַמַּתָּנוֹת", "שֶׁהוּרְמוּ", "מֵעֶרֶב", "יּוֹם", "טוֹב"]) ∧
    (disputed e a = true ↔ e = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

end Talmud.GiftsSeparatedBeforeFestival
