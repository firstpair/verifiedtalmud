import VerifiedTalmud.Catalog
/-! 6:7:2–3. Not only giving it but even taking it in order to give it counts. The first flag marks giving, the second taking in order to give. Rebbi Yehudah: all that was in it; the Sages: only the stack. The first flag marks Rebbi Yehudah’s view, the second hidden vessels. -/
namespace Talmud.GrainStackWithHiddenVessels
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹנָה", "לֹא", "סוֹף", "דָּבָר", "נוֹתְנָהּ", "אֶלָּא", "אֲפִילוּ", "נוֹטְלָהּ", "עַל", "מְנָת", "לִיתְּנָהּ."]
def paragraph3 : List String := ["תַּמָּן", "תַּנֵּינָן", "הַמַּדְלִיק", "אֶת", "הַגָּדִישׁ", "וְהָיוּ", "בוֹ", "כֵלִים", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מְשַׁלֵּם", "כָּל", "מַה", "שֶׁבְּתוֹכוֹ.", "וַחֲכָמִים", "אוֹמְרִים", "אֵינוֹ", "מְשַׁלֵּם", "אֶלָּא", "גְּדִישׁ", "חִטִּין", "אוֹ", "גְּדִישׁ", "שְׂעוֹרִין.", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יְהוּדָה", "תַּמָּן", "הוּא", "אוֹמֵר", "לְרַבּוֹת", "אֶת", "הַטָּמוּן.", "וְכֹא", "הוּא", "אָמַר", "פְּרָט", "לְטָמוּן.", "תַּמָּן", "וְנֶאֱכַל", "הַגָּדִישׁ", "אוֹ", "הַקָּמָה.", "מְמַשְׁמַע", "שֶׁנֶּאֱמַר", "קָמָה", "אֵין", "אָנוּ", "יוֹדְעִין", "שֶׁהַגָּדִישׁ", "בִּכְלָל.", "וּמַה", "תַלְמוּד", "לוֹמַר", "גָּדִישׁ", "לְרַבּוֹת", "אֶת", "הַטָּמוּן.", "וְהָכָא", "שָׂדֶךָ", "בְגָלוּי", "פְּרָט", "לְטָמוּן.", "מִחְלְפָא", "שִׁיטָּתִין", "דְּרַבָּנִין", "תַּמָּן", "אִינּוּן", "אָמְרִין", "פְּרָט", "לְטָמוּן.", "וְכֹא", "אִינּוּן", "אָמְרִין", "לְרַבּוֹת", "אֶת", "הַטָּמוּן.", "תַּמָּן", "אוֹ", "הַקָּמָה", "אוֹ", "הַשָּׂדֶה.", "מַה", "שָׂדְךָ", "בְגָלוּי", "אַף", "כָּל", "דָּבָר", "שֶׁהוּא", "גָלוּי.", "בְּרַם", "הָכָא", "שָׂדֶךָ", "בְגָלוּי", "פְּרָט", "לְטָמוּן.", "קְצִירְךָ", "בְגָלוּי", "פְּרָט", "לְטָמוּן.", "וַהֲוֵי", "מִיעוּט", "אַחַר", "מִיעוּט", "וְאֵין", "מִיעוּט", "אַחַר", "מִיעוּט", "לְרַבּוֹת", "הַטָּמוּן."]

def words : List String := paragraph2 ++ paragraph3
abbrev countsAsGiving (gave tookToGive : Bool) := gave || tookToGive
abbrev paysForVessels (yehudahView vesselsInside : Bool) := yehudahView && vesselsInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "יוֹנָה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "מְשַׁלֵּם"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 10 = ["לֹא", "סוֹף", "דָּבָר", "נוֹתְנָהּ", "אֶלָּא", "אֲפִילוּ", "נוֹטְלָהּ", "עַל", "מְנָת", "לִיתְּנָהּ."]) ∧
    (countsAsGiving g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 10 = ["וַחֲכָמִים", "אוֹמְרִים", "אֵינוֹ", "מְשַׁלֵּם", "אֶלָּא", "גְּדִישׁ", "חִטִּין", "אוֹ", "גְּדִישׁ", "שְׂעוֹרִין."]) ∧
    (paysForVessels false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GrainStackWithHiddenVessels
