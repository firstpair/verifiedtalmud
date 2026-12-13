import VerifiedTalmud.Catalog
/-! 4:3:3–4. Taking the objection’s seventeen and the announced eighteen at face value requires exactly one additional unit. The calculation does not decide how divine names are counted. If each of the three named combinations joins two previously distinct entries, counting eighteen joined blessings requires twenty-one uncombined entries. This is a conditional bookkeeping argument. -/
namespace Talmud.SimonAndLeviOnEighteenBlessings
open Catalog

def paragraph3 : List String := ["אָמַר", "רִבִּי", "סִימוֹן", "כְּנֶגֶד", "שְׁמוֹנֶה", "עֶשְׂרֵה", "חוּלְיוֹת", "שֶׁבְּשִׁדְרָה", "שֶׁבְּשָׁעָה", "שֶׁאָדָם", "עוֹמֵד", "וּמִתְפַּלֵּל", "צָרִיךְ", "לָשׁוּחַ", "בְּכוּלָּן.", "מַה", "טַעַם", "כָּל", "עַצְמוֹתַי", "תֹאמַרְנָה", "יי", "מִי", "כָמוֹךָ."]
def paragraph4 : List String := ["אָמַר", "רִבִּי", "לֵוִי", "כְּנֶגֶד", "שְׁמוֹנֶה", "עֶשְׂרֵה", "הַזְכָּרוֹת", "שֶׁכָּתוּב", "בְּהָבוּ", "לַיי", "בְּנֵי", "אֵלִים.", "אָמַר", "רִבִּי", "חוּנָה", "אִם", "יֹאמַר", "לָךְ", "אָדָם", "שְׁבַע", "עֶשְׂרֵה", "אִינּוּן.", "אֱמוֹר", "לוֹ", "שֶׁל", "מִינִין", "כְּבַר", "קָבְעוּ", "חֲכָמִים", "בְּיַבְנֶה.", "הָתִיב", "רִבִּי", "אֶלְעָזָר", "בֵּי", "רִבִּי", "יוֹסֵי", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "וְהָכְתִיב", "אֵל", "הַכָּבוֹד", "הִרְעִים.", "אָמַר", "לֵיהּ", "וְהָתַנִּי", "כּוֹלֵל", "שֶׁל", "מִינִים", "וְשֶׁל", "פּוֹשְׁעִים", "בְּמַכְנִיעַ", "זֵידִים.", "וְשֶׁל", "זְקֵינִים", "וְשֶׁל", "גֵּרִים", "בְּמִבְטָח", "לַצַּדִּיקִים", "וְשֶׁל", "דָּוִד", "בְּבוֹנֶה", "יְרוּשָׁלַיִם.", "אִית", "לָךְ", "מַסְפְּקָא", "לְכָל", "חָדָא", "וְחָדָא", "מִינְהוֹן", "אַדְכָּרָה."]

def words : List String := paragraph3 ++ paragraph4
def total (single combined pairs : Nat) := single + combined + 2*pairs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 2).take 1 = ["סִימוֹן"]) else
  if p = «rabbi-levi» then decide ((words.drop 25).take 1 = ["לֵוִי"]) else
  if p = «rebbi-huna» then decide ((words.drop 37).take 1 = ["חוּנָה"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 55).take 4 = ["אֶלְעָזָר", "בֵּי", "רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (base n : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 4).take 4 = ["שְׁמוֹנֶה", "עֶשְׂרֵה", "חוּלְיוֹת", "שֶׁבְּשִׁדְרָה"] ∧
     (words.drop 27).take 3 = ["שְׁמוֹנֶה", "עֶשְׂרֵה", "הַזְכָּרוֹת"] ∧
     (words.drop 42).take 3 = ["שְׁבַע", "עֶשְׂרֵה", "אִינּוּן."]) ∧
    (base=17 → (base + n = 18 ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 69).take 5 = ["כּוֹלֵל", "שֶׁל", "מִינִים", "וְשֶׁל", "פּוֹשְׁעִים"] ∧
     (words.drop 76).take 4 = ["וְשֶׁל", "זְקֵינִים", "וְשֶׁל", "גֵּרִים"] ∧
     (words.drop 82).take 4 = ["וְשֶׁל", "דָּוִד", "בְּבוֹנֶה", "יְרוּשָׁלַיִם."]) ∧
    (n + 3 = 18 → total n 0 3 = 21) := by
  refine ⟨by decide, ?_⟩
  unfold total; omega

end Talmud.SimonAndLeviOnEighteenBlessings
