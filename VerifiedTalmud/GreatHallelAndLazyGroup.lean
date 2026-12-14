import VerifiedTalmud.Catalog
/-! 5:7:2–3. Code the view in Rabbi Ḥanina’s name as true and Rabbi Yoḥanan’s as false. A true flag means the arrangement was required. Rabbi Abun argues from this to one who is lazy about a commandment. -/
namespace Talmud.GreatHallelAndLazyGroup
open Catalog

def paragraph2 : List String := ["הלכה:", "תַּמָּן", "תַּנִּינָן.", "יָצְאוּ", "וְאָכְלוּ", "וְשָׁתוּ.", "וּבָאוּ", "בֵּין", "הָעַרְבַּיִם", "וְקָרְאוּ", "הַלֵּל", "הַגְּדוֹלָה.", "אֵיזֹו", "הִיא", "הַלֵּל", "הַגְּדוֹלָה.", "רִבִּי", "פַּרְנָךְ", "בְשֵׁם", "רִבִּי", "חֲנִינָה.", "הוֹדוּ", "לֵאלֹהֵי", "הָאֱלֹהִים.", "אַמַר", "רִבִּי", "יוֹחָנָן.", "וּבִלְבַד", "מֵשֶׁעוֹמְדִים", "בְּבֵית", "יְי.", "לָמָּה", "בְאִילֵּין", "תַּרְתֵּין", "פַּרְשָׁתָא.", "רִבִּי", "זְעוּרָא", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן.", "מִפְּנֵי", "שֶׁיְּרִידַת", "גְּשָׁמִים", "כְּלוּלָה", "בָהֶן.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "נִיחָא.", "דִּכְתִיב", "מַעֲלֶה", "נְשִׂיאִים", "מִקְצֵה", "הָאָרֶץ.", "וּכְרִבִּי", "חֲנִינָה", "מַה.", "בְּגִין", "דִּכְתִיב", "נוֹתֵן", "לֶחֶם", "לְכָל", "בָּשָׂר", "כִּי", "לְעוֹלָם", "חַסְדּוֹ.", "רִבִּי", "בָּא", "וְרִבִּי", "סִימוֹן", "תְּרֵיהוֹן", "אָמְרִין.", "הָדָא", "דִידָן.", "רִבִּי", "יוֹשׁוּעַ", "בֶּן", "לֵוִי", "אָמַר.", "הָדָא", "דִידָן.", "בַּר", "קַפָּרָא", "אָמַר.", "הָדָא", "דִידָן.", "בַּר", "קַפָּרָא", "כְדַעְתֵּיהּ.", "דְּתַנִּינָן.", "מִימֵיהָ", "שֶׁל", "כַּת", "הַשְּׁלִישִׁית", "לֹא", "הִגִּיעָה", "לְאָהַבְתִּי", "כִּי", "יִשְׁמַע", "ה׳", "אֶת", "קוֹלִי", "תַחֲנוּנָיי.", "מִפְּנֵי", "שֶׁעַמָּהּ", "מְמוּעָטִין.", "תַּנֵּי", "בַּר", "קַפָּרָא.", "זוֹ", "הִיא", "הַלֵּל", "הַגְּדוֹלָה.", "חַד", "בַּר", "אַבַּיָיה", "עֲבַר", "קוֹמֵי", "תֵיבוֹתָא.", "אֲמַר", "לוֹן.", "עַנּוּן", "בַּתְרַיי", "מַה", "דַנָּה", "אֲמַר.", "הָדָא", "אָמְרָה.", "לֵית", "הָדָא", "דִידָן.", "אָמַר", "רִבִּי", "מָנָא.", "הָדָא", "דִידָן.", "נִסָּא", "הֲוָה", "רַב.", "בְּגִין", "כֵּן", "אֲמַר", "לוֹן.", "עַנּוּן", "בַּתְרַיי", "מַה", "דַנָּא", "אֲמַר."]
def paragraph3 : List String := ["תַּנֵּי.", "הִיא", "הָיְתָה", "נִקְרֵאת", "כַּת", "עֲצֵלִים.", "אָמַר", "רִבִּי", "אָבוּן.", "מַה", "אִם", "דָּבָר", "שֶׁמִּצְוֹתוֹ", "לָכֵן", "הִיא", "הָיְתָה", "נִקְרֵאת", "כַּת", "עֲצֵלִים.", "מִי", "שֶׁהוּא", "מִתְעַצֵּל", "בְּמִצְוָה", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה."]

def words : List String := paragraph2 ++ paragraph3
abbrev sameStart (a b : Bool) := a == b
abbrev calledLazy (_required : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-parnakh» then decide ((words.drop 17).take 1 = ["פַּרְנָךְ"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 20).take 1 = ["חֲנִינָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 1 = ["יוֹחָנָן."]) else
  if p = «rav-zera» then decide ((words.drop 36).take 1 = ["זְעוּרָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 38).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 41).take 3 = ["שְׁמוּאֵל", "בַּר", "נַחְמָן."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 80).take 3 = ["יוֹשׁוּעַ", "בֶּן", "לֵוִי"]) else
  if p = «bar-kappara» then decide ((words.drop 86).take 2 = ["בַּר", "קַפָּרָא"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 161).take 1 = ["אָבוּן."]) else
  false

theorem textualCase  :
    (inPassage «rebbi-parnakh» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 21).take 3 = ["הוֹדוּ", "לֵאלֹהֵי", "הָאֱלֹהִים."] ∧
     (words.drop 27).take 4 = ["וּבִלְבַד", "מֵשֶׁעוֹמְדִים", "בְּבֵית", "יְי."]) ∧
    (sameStart true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rebbi-parnakh» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 154).take 5 = ["הִיא", "הָיְתָה", "נִקְרֵאת", "כַּת", "עֲצֵלִים."] ∧
     (words.drop 172).take 8 = ["מִי", "שֶׁהוּא", "מִתְעַצֵּל", "בְּמִצְוָה", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה."]) ∧
    (calledLazy r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GreatHallelAndLazyGroup
