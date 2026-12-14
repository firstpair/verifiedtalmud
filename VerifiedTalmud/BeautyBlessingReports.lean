import VerifiedTalmud.Catalog
/-! 9:1:29–31. Record the attribution in the paragraph about passing places of idolatry. The second attribution introduces the objection to the story about Rabban Gamliel. A parallel chain in the name of Rabbi Yoḥanan is not modeled. -/
namespace Talmud.BeautyBlessingReports
open Catalog

def paragraph29 : List String := ["הָעוֹבֵר", "לִפְנֵי", "בָּתֵּי", "עֲבוֹדָה", "זָרָה", "אוֹמֵר", "בֵּית", "גֵּאִים", "יִסַּח", "יי.", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בוּן", "בְּשֵׁם", "רִבִּי", "לֵוִי", "רָאָה", "אוֹתָם", "מְזַבְּלִין", "לַעֲבוֹדָה", "זָרָה", "אוֹמֵר", "זוֹבֵחַ", "לָאֱלֹהִים", "יָחֳרָם."]
def paragraph30 : List String := ["הָרוֹאֶה", "אֶת", "הַכּוּשִי", "וְאֶת", "הַגִּיחוֹר", "וְאֶת", "הַלֶּוְוקָן", "וְאֶת", "הַכִּיפָּח", "וְאֶת", "הַנַּנָּס", "אוֹמֵר", "בָּרוּךְ", "מְשַׁנֶּה", "אֶת", "הַבִּרְיוֹת.", "אֶת", "הַקָּטוּעַ", "אֶת", "הַסּוּמָא", "וְאֶת", "מוּכֵּי", "שְׁחִין", "אוֹמֵר", "בָּרוּךְ", "דַּיָין", "הָאֱמֶת.", "מַתְנִיתִין", "כְּשֶׁהָיוּ", "שְׁלֵמִים", "וְנִשְׁתַּנּוּ.", "אֲבָל", "אִם", "הָיָה", "כֵן", "מִמְּעֵי", "אִמּוֹ", "אוֹמֵר", "בָּרוּךְ", "מְשַׁנֶּה", "אֶת", "הַבִּרְיוֹת."]
def paragraph31 : List String := ["הָרוֹאֶה", "אִילָנוֹת", "נָאִים", "וּבְנֵי", "אָדָם", "נָאִים", "אוֹמֵר", "בָּרוּךְ", "שֶׁכֵּן", "בָּרָא", "בִּרְיוֹת", "נָאוֹת", "בְּעוֹלָמוֹ.", "מַעֲשֶׂה", "בְּרַבָּן", "גַּמְלִיאֵל", "שֶׁרָאָה", "גוֹיָה", "אִשָּׁה", "נָאָה", "וּבִירֵךְ", "עָלֶיהָ.", "לֹא", "כֵּן", "אָמַר", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא", "רִבִּי", "בָּא", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "לֹא", "תְחוֹנֵּם", "לֹא", "תִתֵּן", "עֲלֵיהֶן", "חֵן.", "מַה", "אָמַר.", "[אַבַסְקַנְטָא]", "לֹא", "אָמַר.", "אֶלָּא", "שֶׁכַּךְ", "בָּרָא", "בִּרְיוֹת", "נָאוֹת", "בְּעוֹלָמוֹ.", "שֶׁכֵּן", "אֲפִילוּ", "רָאָה", "גָּמָל", "נָאֶה", "סוּס", "נָאֶה", "חֲמוֹר", "נָאֶה", "אוֹמֵר", "בָּרוּךְ", "שֶׁבָּרָא", "בִּרְיוֹת", "נָאוֹת", "בְּעוֹלָמוֹ.", "זוּ", "דַּרְכּוֹ", "שֶׁל", "רַבָּן", "גַּמְלִיאֵל", "לְהִסְתַּכֵּל", "בַּנָּשִׁים.", "אֶלָּא", "דֶּרֶךְ", "עַקְמוּמִיתָה", "הָיְתָה.", "כְּגוֹן", "הָהֵן", "פופסדס.", "וְהִבִּיט", "בָּהּ", "שֶׁלֹּא", "בְטוֹבָתוֹ."]

def words : List String := paragraph29 ++ paragraph30 ++ paragraph31
abbrev inNameOf (p : Person) : Option Person := if p = «rebbi-yose-b-rebbu-abun» then some «rabbi-levi» else if p = «rav-zera» then some «rabbi-yose-b-chanina» else none

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 11).take 4 = ["יוֹסֵי", "בֵּי", "רִבִּי", "בוּן"]) else
  if p = «rabbi-levi» then decide ((words.drop 17).take 1 = ["לֵוִי"]) else
  if p = «rav-zera» then decide ((words.drop 95).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 98).take 3 = ["יוֹסֵי", "בַּר", "חֲנִינָא"]) else
  if p = «rabban-gamliel» then decide ((words.drop 83).take 2 = ["בְּרַבָּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 107).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בוּן", "בְּשֵׁם", "רִבִּי", "לֵוִי"]) ∧
    (inNameOf «rebbi-yose-b-rebbu-abun» = some «rabbi-levi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 93).take 8 = ["אָמַר", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא"]) ∧
    (inNameOf «rav-zera» = some «rabbi-yose-b-chanina» ∧ inNameOf «rebbi-yose-b-rebbu-abun» ≠ inNameOf «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeautyBlessingReports
