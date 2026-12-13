import VerifiedTalmud.Catalog
/-! 1:11:3. The dietary permission applies to both groups. Test whether that common premise alone distinguishes the additional animals. -/
namespace Talmud.NoahAdditionalAnimals
open Catalog

def words : List String := ["הַכֹּל", "קָרֵב", "בַּבָּמָה.", "בְּהֵמָה", "וְחַיָּה", "וְעוֹפוּת", "גְּדוֹלִים", "וּקְטַנִּים", "זְכָרִים", "וּנְקֵיבוֹת", "תְּמִימִין", "[אֲבָל", "לֹא]", "(וּ)בַעֲלֵי", "מוּמִין.", "טְהוֹרִים", "אֲבָל", "לֹא", "טְמֵאִים.", "הַכֹּל", "קָרֵב", "עוֹלָה", "וְאֵינָן", "טְעוּנִין", "הַפְשֵׁט", "וְנִיתּוּח.", "וְגוֹיִם", "בַּזְּמַן", "הַזֶּה", "רְשָׁאִין", "לַעֲשׂוֹת", "כֵּן.", "זְכָרִים", "וּנְקֵיבוֹת", "מִנְיָין.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "וְאֶת", "הַפָּרוֹת", "הֶעֱלוּ", "עֹלָה", "לַיי.", "תְּמִימִים", "[אֲבָל", "לֹא]", "(וּ)בַעֲלֵי", "מוּמִין", "מְנַיִין.", "אָמַר", "רִבִּי", "יָסָא.", "פָּשַׁט", "רִבִּי", "לָעְזָר", "לַחֲבֵרַיָיא.", "מִכָּל", "הַחַי", "מִכָּל", "בָּשָׂר.", "שֶׁיְּהוּ", "שְׁלֵימִים", "בְּאֵיבָרֵיהֶן", "מֵירָטִים.", "פָּשַׁט", "רִבִּי", "לָעְזָר.", "כֹּל", "צִפּוֹר", "כָּל", "כָּנָף.", "פְּרָט", "לַמֵּירָטִים.", "טְהוֹרִים", "אֲבָל", "לֹא", "טְמֵאִים", "מְנַיִין.", "רִבִּי", "אַבָּא", "בֵרֵיהּ", "דְּרִבִּי", "פַּפַּי", "רִבִּי", "יְהוֹשֻׁעַ", "דְּסִיכְנִין", "בְּשֵׁם", "רִבִּי", "לֵוִי.", "הָגָה", "נֹחַ", "תּוֹרָה", "מִתּוֹךְ", "תּוֹרָה.", "אָמַר.", "כְּבָר", "נֶאֱמַר", "לִי", "כְּיֶרֶק", "עֵשֶׂב", "נָתַתִּי", "לָכֶם", "אֶת", "כֹּל.", "לְאֵיזֶה", "דָבָר", "רִיבָה", "הַכָּתוּב", "בַּטְּהוֹרִין.", "לְקָרְבָּנוֹת.", "וְגוֹיִם", "בִּזְמַן", "הַזֶּה", "רְשָׁאִין", "לַעֲשׂוֹת", "כֵּן.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "יְהוּדָה.", "אָסוּר", "לְיִשְׂרָאֵל", "לְסַיְיעוֹ", "וְאָסוּר", "לְהֵיעָשׂוֹת", "לוֹ", "שָׁלִיחַ."]

def singledOut (food offering : Bool) := food && offering

def inPassage (p : Person) : Bool :=
  if p = «rebbi-joshua-from-sikhnin» then decide ((words.drop 87).take 3 = ["רִבִּי", "יְהוֹשֻׁעַ", "דְּסִיכְנִין"]) else
  if p = «rabbi-levi» then decide ((words.drop 90).take 3 = ["בְּשֵׁם", "רִבִּי", "לֵוִי."]) else
  if p = «noah» then decide ((words.drop 94).take 2 = ["נֹחַ", "תּוֹרָה"]) else
  false

theorem common (f : Bool) :
    (inPassage «rebbi-joshua-from-sikhnin» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «noah» = true ∧
     (words.drop 93).take 5 = ["הָגָה", "נֹחַ", "תּוֹרָה", "מִתּוֹךְ", "תּוֹרָה."] ∧
     (words.drop 102).take 6 = ["כְּיֶרֶק", "עֵשֶׂב", "נָתַתִּי", "לָכֶם", "אֶת", "כֹּל."]) ∧
    (singledOut f false = singledOut (!f) false ∧ singledOut f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem difference (a b : Bool) :
    (inPassage «rebbi-joshua-from-sikhnin» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «noah» = true ∧
     (words.drop 108).take 5 = ["לְאֵיזֶה", "דָבָר", "רִיבָה", "הַכָּתוּב", "בַּטְּהוֹרִין."] ∧
     (words.drop 113).take 1 = ["לְקָרְבָּנוֹת."]) ∧
    (singledOut true a ≠ singledOut true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NoahAdditionalAnimals
