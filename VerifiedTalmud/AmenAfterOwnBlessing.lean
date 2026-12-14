import VerifiedTalmud.Catalog
/-! 5:4:2–4. A true flag means the amen is said only at the end of the series. The other case is an amen after each blessing. Take three walkers in a row with the priest in the middle and equal numbers on both sides. -/
namespace Talmud.AmenAfterOwnBlessing
open Catalog

def paragraph2 : List String := ["הלכה:", "תַּנִּי", "הַפּוֹרֵס", "אֶת", "שְׁמַע", "וְהָעוֹבֵר", "לִפְנֵי", "הַתֵּיבָה", "וְהַנּוֹשֵׂא", "אֶת", "כַּפָּיו", "וְהַקּוֹרֵא", "בַתּוֹרָה", "וְהַמַּפְטִיר", "בְּנָבִיא", "וְהַמְבָרֵךְ", "עַל", "אַחַת", "מִכָּל", "מִצְוֹת", "הָאֲמוּרוֹת", "בַּתּוֹרָה", "לֹא", "יַעֲנֶה", "אַחַר", "עַצְמוֹ", "אָמֵן.", "וְאִם", "עָנָה", "הֲרֵי", "זֶה", "בּוּר.", "אִית", "תְּנָיֵי", "תַּנִּי", "הֲרֵי", "זֶה", "בּוּר.", "וְאִית", "תְּנָיֵי", "תַּנִּי", "הֲרֵי", "זֶה", "חָכָם.", "אָמַר", "רַב", "חִסְדָּא", "מַאן", "דָּמַר", "הֲרֵי", "זֶה", "חָכָם", "בְּעוֹנֶה", "בְּסוֹף.", "וּמַאן", "דָּמַר", "הֲרֵי", "זֶה", "בּוּר", "בְּעוֹנֶה", "עַל", "כָּל", "בְּרָכָה", "וּבְרָכָה."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "חֲנִינָא", "שְׁנַיִם", "יִשְׂרָאֵל", "וְאֶחָד", "כֹּהֵן", "מְמַצְּעִין", "אֶת", "הַכֹּהֵן.", "אֵימָתַי", "בִּזְמַן", "שֶׁכּוּלָּם", "שָׁוִין.", "אֲבָל", "אִם", "הָיָה", "אֶחָד", "מֵהֶן", "תַּלְמִיד", "חָכָם", "מְמַצְּעִין", "אֶת", "הֶחָבֵר."]
def paragraph4 : List String := ["אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "מִיָּמַי", "לֹא", "בֵּרַכְתִּי", "לִפְנֵי", "כֹהֵן", "וְלֹא", "הִנַּחְתִּי", "יִשְׂרָאֵל", "לְבָרֵךְ", "לְפָנַי."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev wise (atEnd : Bool) := atEnd
abbrev boor (atEnd : Bool) := !atEnd

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 46).take 1 = ["חִסְדָּא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 66).take 1 = ["חֲנִינָא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 90).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 49).take 5 = ["הֲרֵי", "זֶה", "חָכָם", "בְּעוֹנֶה", "בְּסוֹף."]) ∧
    (wise e ≠ boor e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n m : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 67).take 7 = ["שְׁנַיִם", "יִשְׂרָאֵל", "וְאֶחָד", "כֹּהֵן", "מְמַצְּעִין", "אֶת", "הַכֹּהֵן."]) ∧
    (n = 3 → m + 1 + m = n → m = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AmenAfterOwnBlessing
