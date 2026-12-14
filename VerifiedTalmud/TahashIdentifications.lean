import VerifiedTalmud.Catalog
/-! 2:3:3. Code the dye-name as zero and the fur-name as one. The rabbis give a third explanation. He teaches that it had one horn. The creature is said to have been made for Moses in the wilderness. -/
namespace Talmud.TahashIdentifications
open Catalog

def words : List String := ["רִבִּי", "אֶלְעָזָר", "שָׁאַל.", "מָהוּ", "לַעֲשׂוֹת", "אוֹהֶל", "מֵעוֹר", "בְּהֵמָה", "טְמֵיאָה.", "וְהָכְתִיב", "וְעוֹרוֹת", "תְּחָשִׁים.", "רִבִּי", "יוּדְה", "רִבִּי", "נְחֶמְיָה", "וְרַבָּנִן.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "טִיינוֹן.", "לְשֵׁם", "צִבְעוֹ", "נִקְרָא.", "וְרִבִּי", "נְחֶמְיָה", "אָמַר.", "גלקטינן.", "וְרַבָּנִן", "אָמְרִין.", "מִין", "חַיָּה", "טְהוֹרָה", "וְגִדּוּלָּהּ", "בַּמִּדְבָּר.", "וַתְיָיא", "כַּיי", "דָּמַר", "רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "יוֹסֵי", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "רִבִּי", "מֵאִיר.", "כְּמִין", "חַיָּה", "טְהוֹרָה", "בָּרָא", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לְמֹשֶׁה", "בַּמִּדְבָּר.", "כֵּיוָן", "שֶׁעָשָׂה", "בָהּ", "מְלֶאכֶת", "הַמִּשְׁכָּן", "נִגְנְזָה.", "רִבִּי", "אָבוּן", "אָמַר.", "קֶרֶשׁ", "הָיָה", "שְׁמָהּ.", "תַּנֵּי", "רִבִּי", "הוֹשַׁעְיָה.", "דְּחָדָא", "קֶרֶן.", "וְתִיטַב", "לָיי", "מִשּׁוֹר", "פָּר", "מַקְרִין", "וּמַפְרִיס.", "מִקֶּרֶן", "כָתַב", "רַחֲמָנָא."]

abbrev reading (p : Person) : Option Nat := if p = «rabbi-yehudah-b-ilai» then some 0 else if p = «rabbi-nehemiyah» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["אֶלְעָזָר", "שָׁאַל."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 2 = ["יְהוּדָה", "אוֹמֵר."]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 15).take 1 = ["נְחֶמְיָה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 43).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 46).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-meir» then decide ((words.drop 51).take 1 = ["מֵאִיר."]) else
  if p = «moses» then decide ((words.drop 59).take 1 = ["לְמֹשֶׁה"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 68).take 1 = ["אָבוּן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 75).take 1 = ["הוֹשַׁעְיָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 17).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר.", "טִיינוֹן."] ∧
     (words.drop 24).take 4 = ["וְרִבִּי", "נְחֶמְיָה", "אָמַר.", "גלקטינן."]) ∧
    (reading «rabbi-yehudah-b-ilai» = some 0 ∧ reading «rabbi-nehemiyah» = some 1 ∧ reading «rabbi-yehudah-b-ilai» ≠ reading «rabbi-nehemiyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 76).take 2 = ["דְּחָדָא", "קֶרֶן."]) ∧
    (h = 1 → 2 - h = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TahashIdentifications
