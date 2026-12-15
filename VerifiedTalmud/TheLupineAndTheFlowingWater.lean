import VerifiedTalmud.Catalog
/-! 6:1:10. Zeriqan reports Zeira’s question. Water to come was intended in advance, unlike a substitute for the dropped lupine. The catalog uses Zerika for Zeriqan. Ḥiyya connects the blessing with breaking bread. Ḥiyya bar Abba infers repetition if the loaf is missed. Tanḥum bar Yudan adds a formula of praise. The test assumes no intended substitute. -/
namespace Talmud.TheLupineAndTheFlowingWater
open Catalog

def words : List String := ["רִבִּי", "זְרִיקָן", "אָמַר", "רִבִּי", "זְעוּרָא", "בָּעֵי", "אֲהֵן", "דִּנְסַב", "תּוּרְמוּסֶא", "וּמְבָרֵךְ", "עִילוֹי", "וְנָפַל", "מִינֵיהּ", "מַהוּ", "מְבָ‍רְכָה", "עִילוֹי", "זְמָן", "תִּנְיָינוּת.", "מַה", "בֵּינוֹ", "לְבֵין", "אַמַּת", "הַמַּיִם.", "אָ‍מְרִין", "תַּמָּן", "לְכַךְ", "כִּיוֵּן", "דַּעְתּוֹ", "מִתְּחִילָּה.", "בְּרַם", "הָכָא", "לֹא", "לְכַךְ", "כִּיוֵּן", "דַּעְתּוֹ", "מִתְּחִילָּה.", "תַּנִּי", "רִבִּי", "חִיָיא", "אֵין", "מְבָ‍רְכִין", "עַל", "הַפַּת", "אֶלָּא", "בְשָׁעָה", "שֶׁהוּא", "פּוֹרֵס.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "וָוא", "הֲדָא", "אָ‍מְרָה", "אֲהֵן", "דִּנְסַב", "עִיגּוּלָא", "וּמְבָרֵךְ", "עִילוֹי", "וְהָכָא", "לֹא", "אָתִי", "בְיָדֵיהּ", "צָרִיךְ", "מְבָ‍רְכָה", "עִילוֹי", "זְמָן", "תִּנְיָינוּת.", "אָמַר", "רִבִּי", "תַּנְחוּם", "בַּר", "יוּדָן", "צָרִיךְ", "לוֹמַר", "בָּרוּךְ", "שֵׁם", "כְּבוֹד", "מַלְכוּתוֹ", "לְעוֹלָם", "וָעֶד.", "שֶׁלֹּא", "לְהַזְכִּיר", "שֵׁם", "שָׁמַיִם", "לְבַטָּלָה."]

abbrev repeatBlessing (originalAvailable replacementIntended : Bool) := !(originalAvailable || replacementIntended)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְרִיקָן"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 36).take 3 = ["תַּנִּי", "רִבִּי", "חִיָיא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 48).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "וָוא"]) else
  if p = «rebbi-tanhum-b-yudan» then decide ((words.drop 69).take 4 = ["רִבִּי", "תַּנְחוּם", "בַּר", "יוּדָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-tanhum-b-yudan» = true ∧
     (words.drop 18).take 5 = ["מַה", "בֵּינוֹ", "לְבֵין", "אַמַּת", "הַמַּיִם."] ∧
     (words.drop 29).take 7 = ["בְּרַם", "הָכָא", "לֹא", "לְכַךְ", "כִּיוֵּן", "דַּעְתּוֹ", "מִתְּחִילָּה."]) ∧
    (repeatBlessing false false = true ∧ repeatBlessing false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rebbi-tanhum-b-yudan» = true ∧
     (words.drop 43).take 4 = ["אֶלָּא", "בְשָׁעָה", "שֶׁהוּא", "פּוֹרֵס."] ∧
     (words.drop 63).take 5 = ["צָרִיךְ", "מְבָ‍רְכָה", "עִילוֹי", "זְמָן", "תִּנְיָינוּת."]) ∧
    (repeatBlessing a false = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheLupineAndTheFlowingWater
