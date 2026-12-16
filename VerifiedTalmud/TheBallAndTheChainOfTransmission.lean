import VerifiedTalmud.Catalog
/-! 10:1:21. Count each collective as one recipient. Start with Moses after reception at Sinai and count adjacent pairs. In the stated chain the Great Assembly receives from the prophets and has no outgoing transfer. -/
namespace Talmud.TheBallAndTheChainOfTransmission
open Catalog

def words : List String := ["דִּבְרֵי", "חֲכָמִים", "כַּדָּרְבוֹנוֹת.", "אָמַר", "רִבִּי", "חוּנָה.", "כִּדְרוֹר", "נָאוֹת.", "תַּמָּן", "קָרְיָין", "לְמַרְגָּלִיתָא", "דִּירָה.", "דָּבָר", "אַחֵר.", "כַּדָּרְבוֹנוֹת.", "כְּכַדּוּר", "הַזֶּה", "בֵּין", "הַבָּנוֹת.", "מַה", "הַכַּדּוּר", "הַזֶּה", "מֻקְלֶטֶת", "מִיָּד", "לְיָד", "וְסוֹפָהּ", "לָנוּחַ", "בְּיָד", "אֶחָד.", "כָּךְ", "משֶׁה", "קִיבֵּל", "תּוֹרָה", "מִסִּינַי", "וּמְסָרָהּ", "לִיהוֹשֻׁעַ", "וִיהוֹשֻׁעַ", "לִזְקֵינִים", "וּזְקֵינִים", "לִנְבִיאִים", "וּנְבִיאִים", "מְסָרוּהָ", "לְאַנְשֵׁי", "כְנֶסֶת", "הַגְּדוֹלָה.", "דָּבָר", "אַחֵר.", "כַּדָּרְבוֹנוֹת.", "שְׁלֹשָׁה", "שֵׁמוֹת", "יֵשׁ", "לוֹ.", "מַרְדֵּעַ", "דָּרְבָן", "וּמַלְמַד.", "מַרְדֵּעַ", "שֶׁהוּא", "מוֹרֶה", "דֵיעָה", "בַפָּרָה.", "דָּרְבָן", "שֶׁהוּא", "מַשְׁרֶה", "בִינָה", "בַפָּרָה.", "מַלְמַד", "שֶׁהוּא", "מְלַמֵּד", "אֶת", "הַפָּרָה", "לַחֲרוֹשׁ", "בִּשְׁבִיל", "לִיתֵּן", "חַיִים", "לְבַעֲלֶיהָ.", "אָמַר", "רִבִּי", "חָמָא", "בַּר", "חֲנִינָה.", "אִם", "לְפָרָתוֹ", "עוֹשֶׂה", "אָדָם", "דָּרְבָן.", "לְיִצְרוֹ", "הָרַע", "שֶׁהוּא", "מַעֲבִירוֹ", "מֵחַיֵּי", "הָעוֹלָם", "הַזֶּה", "וּמֵחַיֵּי", "הָעוֹלָם", "הַבָּא", "עַל", "אַחַת", "כַּמָּה", "וְכַמָּה."]

inductive Recipient where | mosesStage | joshuaStage | elders | prophets | assembly deriving DecidableEq
open Recipient
abbrev chain104 := [Recipient.mosesStage,Recipient.joshuaStage,elders,prophets,assembly]
abbrev transfers104 := chain104.zip chain104.tail

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 30).take 1 = ["משֶׁה"]) else
  if p = «joshua» then decide ((words.drop 35).take 1 = ["לִיהוֹשֻׁעַ"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 19).take 6 = ["מַה", "הַכַּדּוּר", "הַזֶּה", "מֻקְלֶטֶת", "מִיָּד", "לְיָד"] ∧
     (words.drop 30).take 8 = ["משֶׁה", "קִיבֵּל", "תּוֹרָה", "מִסִּינַי", "וּמְסָרָהּ", "לִיהוֹשֻׁעַ", "וִיהוֹשֻׁעַ", "לִזְקֵינִים"]) ∧
    (transfers104.length = 4 ∧ transfers104.head? = some (Recipient.mosesStage,Recipient.joshuaStage)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 25).take 4 = ["וְסוֹפָהּ", "לָנוּחַ", "בְּיָד", "אֶחָד."] ∧
     (words.drop 38).take 7 = ["וּזְקֵינִים", "לִנְבִיאִים", "וּנְבִיאִים", "מְסָרוּהָ", "לְאַנְשֵׁי", "כְנֶסֶת", "הַגְּדוֹלָה."]) ∧
    (transfers104.getLast? = some (prophets,assembly) ∧ assembly ∉ transfers104.map Prod.fst) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBallAndTheChainOfTransmission
