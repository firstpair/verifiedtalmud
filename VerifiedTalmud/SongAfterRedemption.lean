import VerifiedTalmud.Catalog
/-! 5:4:3. The flags mark a miracle, a redemption that is only beginning, and one outside the land. The passage answers an objection from Egypt with the second flag. The answer given first is that they were outside the land. The passage adds another answer, which this model does not encode. -/
namespace Talmud.SongAfterRedemption
open Catalog

def words : List String := ["מַה", "תַּלְמוּד", "לוֹמַר", "לֵאמֹר.", "לֵאמֹר", "לְדוֹרוֹת.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "חֲנִינָה.", "כְּהָדֵין", "פְּסוּקָא.", "מֹֹשֶׁה", "אָמַר", "אָשִׁירָה.", "וְהֵן", "עוֹנִין", "אַחֲרָיו", "אָשִׁירָה", "לַיי", "כִּי", "גָאֹה", "גָּאָה", "סוּס", "וְרוֹכְבוֹ", "רָמָה", "בַיָּם.", "מֹשֶׁה", "אָמַר", "עָזִּי", "וְזִמְרָת", "וְהֵן", "עוֹנִין", "אַחֲרָיו", "עָזִּי", "וְזִמְרָת", "יָ׳הּ.", "כְּתִיב", "בִּפְרוֹעַ", "פְּרָעוֹת", "בְּיִשְׂרָאֵל", "בְּהִתְנַדֵּב", "עָם.", "הִתְנַדְּבוּ", "רָאשֵׁי", "עָם.", "כְּשֶׁהַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עוֹשֶׂה", "לָהֶן", "נִיסִּים", "יְהוּ", "אוֹמְרִים", "שִׁירָה.", "הָתִיבוּן.", "הֲרֵי", "גְּאוּלַּת", "מִצְרַיִם.", "שַׁנְיָיא", "הִיא", "שֶׁהִיא", "תְּחִילַּת", "גְּאוּלָּתָן.", "הָתִיבוּן.", "הֲרֵי", "גְּאוּלַּת", "מָרְדֳּכַי", "וְאֶסְתֵּר.", "שַׁנְיָיא", "הִיא.", "שֶׁהָיוּ", "בְחוּצָה", "לָאָרֶץ.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "מָרְדֳּכָי", "וְאֶסְתֵּר", "מְשּׂוֹנְאֵיהֶן", "נִגְאֲלוּ.", "לֹא", "נִגְאֲלוּ", "מִן", "הַמַּלְכוּת."]

abbrev songDue (miracle beginning abroad : Bool) := miracle && !beginning && !abroad

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 7).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 2 = ["יוֹסֵי", "בֵּירִבִּי"]) else
  if p = «moses» then decide ((words.drop 15).take 1 = ["מֹֹשֶׁה"]) else
  if p = «mordekhai» then decide ((words.drop 70).take 1 = ["מָרְדֳּכַי"]) else
  if p = «esther» then decide ((words.drop 81).take 1 = ["וְאֶסְתֵּר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «moses» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     (words.drop 49).take 9 = ["כְּשֶׁהַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עוֹשֶׂה", "לָהֶן", "נִיסִּים", "יְהוּ", "אוֹמְרִים", "שִׁירָה."] ∧
     (words.drop 62).take 5 = ["שַׁנְיָיא", "הִיא", "שֶׁהִיא", "תְּחִילַּת", "גְּאוּלָּתָן."]) ∧
    (songDue true b false = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «moses» = true ∧
     inPassage «mordekhai» = true ∧
     inPassage «esther» = true ∧
     (words.drop 68).take 4 = ["הֲרֵי", "גְּאוּלַּת", "מָרְדֳּכַי", "וְאֶסְתֵּר."] ∧
     (words.drop 74).take 3 = ["שֶׁהָיוּ", "בְחוּצָה", "לָאָרֶץ."]) ∧
    (songDue true false a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SongAfterRedemption
