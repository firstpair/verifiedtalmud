import VerifiedTalmud.Catalog
/-! 4:1:2–3. The first flag marks a wife, the second one who is partly his wife, as a betrothed woman or one awaiting levirate marriage. “His wife” is repeated to include even a partial wife. The first flag marks a married woman, the second one who says “let my husband bring me and I will drink”. A married woman can say so; a betrothed woman knew she could not drink and entered the doubt herself. Rabbi Yose here is the Amora; the project identifies him with Rabbi Yose bar Zevida, an assumption. -/
namespace Talmud.BetrothedWomanAndBeitShammaisReason
open Catalog

def paragraph2 : List String := ["הלכה:", "אֲרוּסָה", "וְשׁוֹמֶרֶת", "יָבָם", "כול׳.", "וְיַשְׁקֶינָּהּ.", "גְּזֵירַת", "הַכָּתוּב", "הִיא.", "וְהֵבִיא", "הָאִישׁ", "אֶת", "אִשְׁתּוֹ", "אֶל", "הַכֹּהֵן.", "וְלֹא", "יְקַנֵּא", "לָהּ.", "הַתּוֹרָה", "אָמְרָה.", "וְקִנֵּא", "אֶת", "אִשְׁתּוֹ.", "וְקִנֵּא", "אֶת", "אִשְׁתּוֹ.", "אֲפִילוּ", "מִקְצַת", "אִשְׁתּוֹ."]
def paragraph3 : List String := ["מַתְנִיתִין", "דְּבֵית", "שַׁמַּי.", "דְּבֵית", "שַׁמַּי", "אוֹמְרִים.", "נוֹטֶלֶת", "כְּתוּבָּתָהּ", "וְלֹא", "שׁוֹתָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תַּמָּן", "טַעֲמַייהוּ", "דְּבֵית", "שַׁמַּי.", "אוֹמֶרֶת.", "הָבֵיא", "לִי", "בַעֲלִי", "וַאֲנִי", "שׁוֹתָה.", "בְּרַם", "הָכָא", "יוֹדַעַת", "הָיְיתָ", "שֶׁאֵין", "אֲרוּסָה", "שׁוֹתָה.", "לָמָּה", "הִכְנִיסָה", "עַצְמָהּ", "לְמִסְפֵּק", "הַמְרוּבֶּה", "הַזֶּה.", "בִּשְׁבִיל", "לְפוֹסְלָהּ", "מִכְּתוּבָּתָהּ."]

def words : List String := paragraph2 ++ paragraph3
abbrev warningValid (wife partlyWife : Bool) := wife || partlyWife
abbrev keepsKetubah (married willingToDrink : Bool) := married && willingToDrink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 39).take 4 = ["אָמַר", "רִבִּי", "יוֹסֵי.", "תַּמָּן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 26).take 2 = ["אֲפִילוּ", "מִקְצַת"]) ∧
    (warningValid false true = true ∧ warningValid false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 54).take 4 = ["יוֹדַעַת", "הָיְיתָ", "שֶׁאֵין", "אֲרוּסָה"]) ∧
    (keepsKetubah true true = true ∧ keepsKetubah false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BetrothedWomanAndBeitShammaisReason
