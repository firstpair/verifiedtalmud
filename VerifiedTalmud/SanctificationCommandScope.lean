import VerifiedTalmud.Catalog
/-! 4:2:6–7. A true flag marks an Israelite. The answer rests on the verse cited before Rabbi Imi. The flag records whether he is threatened with death. The story reports the same refusal either way. -/
namespace Talmud.SanctificationCommandScope
open Catalog

def paragraph6 : List String := ["רִבִּי", "אָבוּנָא", "בָּעָא", "קוֹמֵי", "רִבִּי", "אִימִּי", "גּוֹיִם", "מַהוּ", "שֶׁיְּהוּ", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵּׁם.", "אָמַר", "לֵיהּ", "וְנִקְדַּשְׁתִּי", "בְּתוֹךְ", "בְּנֵי", "יִשְׂרָאֵל.", "יִשְׂרָאֵל", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵּׁם", "וְאֵין", "הַגּוֹיִם", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵּׁם.", "רִבִּי", "נָסָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "לְדָבָר", "הַזֶּה", "יִסְלַח", "יי", "לְעַבְדֶּךָ", "וגו׳.", "יִשְׂרָאֵל", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵּׁם", "וְאֵין", "הַגּוֹיִם", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵּׁם."]
def paragraph7 : List String := ["רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "הֲוָה", "מְחַיֵיט", "גַּבֵּי", "חַד", "אֲרַמָּאִי", "בְּרוֹמֵי.", "אַיְיתֵי", "לֵיהּ", "בָּשָׂר", "דִּנְבֵילָה", "אֲמַר", "לֵיהּ", "אֲכוֹל.", "אֲמַר", "לֵיהּ", "לֵינָא", "אֲכִיל.", "אֲמַר", "לֵיהּ", "אֲכוֹל", "דִּלָכֵן", "אֲנָא", "קְטִילְנָא", "לָךְ.", "אֲמַר", "לֵיהּ", "אִין", "בְּעִית", "מִיקְטַל", "קְטוֹל", "דַּאֲנָא", "לֵינָא", "מֵיכַל", "בָּשָׂר", "דִּנְבֵילָה.", "אֲמַר", "לֵיהּ", "מָהֵן", "מוֹדַע", "לָךְ", "דְּאִילּוּ", "אֲכָלָת", "הֲוֵינָא", "קְטִיל", "לָךְ.", "אוֹ", "יְהוּדַיי", "יְהוּדַיי", "אוֹ", "אֲרַמָּאי", "אֲרַמָּאי.", "אָמַר", "רִבִּי", "מָנָא", "אִילּוּ", "הֲוָה", "רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "שָׁמַע", "מִילֵּיהוֹן", "דְּרַבָּנִין", "מֵיכַל", "הֲוָה."]

def words : List String := paragraph6 ++ paragraph7
abbrev commanded (israel : Bool) := israel
abbrev refuses (_threatened : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 5).take 1 = ["אִימִּי"]) else
  if p = «rebbi-nasa» then decide ((words.drop 31).take 1 = ["נָסָא"]) else
  if p = «rebbi-abba-b-zamina» then decide ((words.drop 57).take 3 = ["אַבָּא", "בַּר", "זְמִינָא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-nasa» = true ∧
     inPassage «rebbi-abba-b-zamina» = true ∧
     (words.drop 19).take 11 = ["יִשְׂרָאֵל", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵּׁם", "וְאֵין", "הַגּוֹיִם", "מְצוּוִּין", "עַל", "קִידּוּשׁ", "הַשֵּׁם."]) ∧
    (commanded a ≠ commanded b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-nasa» = true ∧
     inPassage «rebbi-abba-b-zamina» = true ∧
     (words.drop 86).take 9 = ["אִין", "בְּעִית", "מִיקְטַל", "קְטוֹל", "דַּאֲנָא", "לֵינָא", "מֵיכַל", "בָּשָׂר", "דִּנְבֵילָה."]) ∧
    (refuses t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SanctificationCommandScope
