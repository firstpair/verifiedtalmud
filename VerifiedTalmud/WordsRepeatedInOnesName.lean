import VerifiedTalmud.Catalog
/-! 2:1:17. An attributed repetition is a pair of a setting and a source. The model distinguishes retaining the words from retaining their attribution. -/
namespace Talmud.WordsRepeatedInOnesName
open Catalog

def words : List String := ["וְרִבִּי", "יוֹחָנָן", "בָּעֵי", "דְּיֵימְרוּן", "שְׁמַעְתָּא", "מִן", "שְׁמֵיהּ.", "אַף", "דָּוִד", "בִּיקֵּשׁ", "עָלֶיהָ", "רַחֲמִים", "אָגוּרָה", "בְאָהֳלֶךָ", "עוֹלָמִים.", "רִבִּי", "פִינְחָס", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וְכִי", "עָלַת", "עַל", "לֵב", "דָּוִד", "שֶׁהוּא", "חַי", "לְעוֹלָם", "אֶלָּא", "אָמַר", "דָּוִד", "אֶזְכֶּה", "שֶּׁיְּהוּ", "דְבָרַי", "נֶאֱמָרִין", "עַל", "שְׁמִי", "בְבָתֵּי", "כְנֵיסִיּוֹת", "וּבְבָתֵּי", "מִדְרָשׁוֹת.", "מְהַנְיָא", "לֵיהּ.", "לֵוִי", "בַּר", "נְזִירָא", "אָמַר", "כָּל", "הָאוֹמֵר", "שְׁמוּעָה", "מִשֵּׁם", "אוֹמְרָהּ", "שִׂפְתוֹתָיו", "רוֹחֲשׁוֹת", "עִמּוֹ", "בַקֶּבֶר.", "מַה", "טַעַם", "דּוֹבֵב", "שִׂפְתֵי", "יְשֵׁנִים.", "כְּכוֹמֶר", "הַזֶּה", "שֶׁל", "עֲנָבִים", "שֶׁהוּא", "זָב", "מֵאֵילָיו.", "רִבִּי", "חֲנִינַא", "בַּר", "פַּפַּאי", "וְרִבִּי", "סִימוֹן", "חַד", "אָמַר", "כְּהָדֵין", "דְּשָׁתֵי", "קוֹנְדִּיטוֹן.", "וְחָרָנָה", "אָמַר", "כְּהָדֵין", "דְּשָׁתֵי", "חֲמָר", "עַתִּיק", "אַף", "עַל", "גַּב", "דְּהוּא", "שָׁתֵי", "לֵיהּ", "טַעֲמֵיהּ", "בְּפוּמֵיהּ."]

inductive Venue where | synagogue | studyHouse deriving DecidableEq
def namedAt (p : Person) (v : Venue) (reports : List (Venue × Person)) := (v,p) ∈ reports
def both (p : Person) (rs : List (Venue × Person)) := namedAt p .synagogue rs ∧ namedAt p .studyHouse rs

def inPassage (p : Person) : Bool :=
  if p = «levi-b-the-nazir» then decide ((words.drop 45).take 3 = ["לֵוִי", "בַּר", "נְזִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «king-david» then decide ((words.drop 31).take 2 = ["אָמַר", "דָּוִד"]) else
  false

theorem david  :
    (inPassage «king-david» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 10 = ["אֶזְכֶּה", "שֶּׁיְּהוּ", "דְבָרַי", "נֶאֱמָרִין", "עַל", "שְׁמִי", "בְבָתֵּי", "כְנֵיסִיּוֹת", "וּבְבָתֵּי", "מִדְרָשׁוֹת."]) ∧
    (both «king-david» [(.synagogue,«king-david»),(.studyHouse,«king-david»)] ∧ ¬ both «king-david» [(.synagogue,«king-david»)]) := by
  refine ⟨by decide, ?_⟩
  simp [both, namedAt]

theorem retained (v : Venue) (rest : List (Venue × Person)) :
    (inPassage «levi-b-the-nazir» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 49).take 9 = ["כָּל", "הָאוֹמֵר", "שְׁמוּעָה", "מִשֵּׁם", "אוֹמְרָהּ", "שִׂפְתוֹתָיו", "רוֹחֲשׁוֹת", "עִמּוֹ", "בַקֶּבֶר."]) ∧
    (namedAt «king-david» v ((v,«king-david») :: rest)) := by
  refine ⟨by decide, ?_⟩
  simp [namedAt]

end Talmud.WordsRepeatedInOnesName
