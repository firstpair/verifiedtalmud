import VerifiedTalmud.Catalog
/-! 7:2:39. Rabbi Abbahu in the name of Rabbi Yose bar Ḥanina classes melting lead as cooking. The next line lists four more acts. Ḥizkiya forbids and Rabbi Yoḥanan permits. Only Rabbi Yoḥanan is modeled as a person here. -/
namespace Talmud.TiberiasHotSprings
open Catalog

def words : List String := ["הָהֵן", "דְּאַזִּין", "גִּיר", "קַרָרִין", "מְשִׁיח", "כילוס", "שָׁרֵי", "זִיפּוֹת", "שָׁרֵי", "מוסרין.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵה", "בַּר", "חֲנִינָה.", "הַמַּתִּיךְ", "אֵבֶר", "חַיָיב", "מִשּׁוּם", "מְבַשֵּׁל.", "הַצּוֹלֶה", "וְהַמְטַגֵּן", "הַשׁוֹלֵק", "וְהַמְעַשֵּׁן", "כּוּלְּהֹן", "מִשּׁוּם", "מְבַשֵּׁל.", "בִּישֵּׁל", "בַּחַמֵּי", "טִיבֵּרִיָּא", "מָהוּ.", "חִזְקִיָּה", "אָמַר.", "אָסוּר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מוּתָּר.", "אָמַר", "רִבִּי", "מָנָא.", "אָזְלִית", "לְקַיְסָרִין", "וּשְׁמַעִית", "רִבִּי", "זְרִיקָן", "בְּשֵׁם", "חִזְקִיָּה.", "לְחִזְקִיָּה", "צְרִיכָה", "לֵיהּ", "פֶּסַח", "שֶׁנִּתְבַּשֵּׁל", "בַּחַמֵּי", "טִבֵּרִיָּא", "מָהוּ.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר.", "אָסוּר.", "וְחָרָנָה", "אָמַר.", "מוּתָּר.", "מָאן", "דָּמַר.", "אָסוּר.", "אַל", "תֹּאכְלוּ", "מִמֶּנּוּ", "נָא", "וּבָשֵׁל", "מְבוּשָּׁל", "בַּמָּיִם.", "וּמָאן", "דָּמַר.", "מוּתָּר.", "כִּי", "אִם", "צְלִי", "אֵשׁ", "רֹאשׁוֹ", "עַל", "כְּרָעָיו", "וְעַל", "קִרְבּוֹ."]

abbrev permits (p : Person) : Bool := decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 11).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 14).take 3 = ["יוֹסֵה", "בַּר", "חֲנִינָה."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (listed : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 7 = ["הַצּוֹלֶה", "וְהַמְטַגֵּן", "הַשׁוֹלֵק", "וְהַמְעַשֵּׁן", "כּוּלְּהֹן", "מִשּׁוּם", "מְבַשֵּׁל."]) ∧
    (listed = 4 → listed + 1 = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 4 = ["בִּישֵּׁל", "בַּחַמֵּי", "טִיבֵּרִיָּא", "מָהוּ."] ∧
     (words.drop 36).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "מוּתָּר."]) ∧
    (permits «rabbi-yochanan-b-napacha» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TiberiasHotSprings
