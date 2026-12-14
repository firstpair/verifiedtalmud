import VerifiedTalmud.Catalog
/-! 5:6:3. Let k and n be the string counts of the two instruments and e the extra strings. The text gives no figures here. The second explanation, reported in Rav Yosef’s name, again mentions extra strings. The difference is whatever that surplus is. -/
namespace Talmud.HarpAndLyreStrings
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "אָמַר.", "הִיא", "נֶבֶל", "הִיא", "כִינּוֹר.", "נִימִין", "יְתֵירוֹת", "בֵּין", "זֶה", "לָזֶה.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "אַבָּא.", "לָמָּה", "נִקְרָא", "שְׁמוֹ", "נֶבֶל.", "שֶׁהוּא", "מַלְבִּין", "כַּמָּה", "מִינֵי", "זֶמֶר.", "רִבִּי", "חוּנָה", "בְשֵׁם", "רַב", "יוֹסֵף.", "עַל", "יְדֵי", "עוֹר", "שֶׁאֵינוֹ", "עָבוּד", "וְעַל", "יְדֵי", "נִימִין", "יְתֵירוֹת", "הָיָה", "מַלְבִּין", "כַּמָּה", "מִינֵי", "זֶמֶר.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "עוּגָב", "זֶה", "אֻרְדָּבְלִס.", "תַּנֵּי", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "לֹא", "הָיָה", "אֻרְדָּבְלִיס", "בִּירוּשָׁלִַם", "מִפְּנֵי", "שֶׁהוּא", "סוֹרֵחַ", "אֶת", "הַנְּעִימָה."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 3 = ["חִיָיה", "בַּר", "בָּא"]) else
  if p = «rebbi-huna» then decide ((words.drop 29).take 1 = ["חוּנָה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 31).take 2 = ["רַב", "יוֹסֵף."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 48).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 57).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  false

theorem textualCase (n k e : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 9 = ["הִיא", "נֶבֶל", "הִיא", "כִינּוֹר.", "נִימִין", "יְתֵירוֹת", "בֵּין", "זֶה", "לָזֶה."]) ∧
    (n = k + e → 0 < e → k < n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n k e : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 33).take 9 = ["עַל", "יְדֵי", "עוֹר", "שֶׁאֵינוֹ", "עָבוּד", "וְעַל", "יְדֵי", "נִימִין", "יְתֵירוֹת"]) ∧
    (n = k + e → n - k = e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HarpAndLyreStrings
