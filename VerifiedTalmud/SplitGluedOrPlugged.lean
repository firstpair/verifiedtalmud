import VerifiedTalmud.Catalog
/-! 3:6:1. The flags say whether it was split and glued, assembled from pieces, or plugged so as to obstruct the blowing. At 3:6:2 the first clauses are assigned to Rabbi Natan, and Rabbi Yohanan’s tradition also assigns the plugging clause to him. Only obstruction of the blowing matters. -/
namespace Talmud.SplitGluedOrPlugged
open Catalog

def words : List String := ["משנה:", "שׁוֹפָר", "שֶׁנִּסְדַּק", "וְדִיבְּקוֹ", "פָּסוּל.", "דִּיבֵּק", "שִׁיבְרֵי", "שׁוֹפָרוֹת", "פָּסוּל.", "נִיקַּב", "וּסְתָמוֹ", "אִם", "עִיכֵּב", "אֶת", "הַתְּקִיעָה", "פָּסוּל.", "וְאִם", "לָאו", "כָּשֵׁר:"]

def context3s6p2 : List String := ["הלכה:", "שׁוֹפָר", "שֶׁנִּסְדַּק", "וְדִיבְּקוֹ", "פָּסוּל.", "לְמִי", "נִצְרְכָה.", "לָרִבִּי", "נָתָן.", "דִּיבֵּק", "שִׁיבְרֵי", "שׁוֹפָרוֹת", "פָּסוּל.", "עוֹד", "הִיא", "דְרִבִּי", "נָתָן.", "נִיקַּב", "וּסְתָמוֹ.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "נָתָן", "הִיא.", "דְּתַנֵּי.", "נִיקֵּב", "וּסְתָמוֹ", "בֵין", "בְּמִינוֹ", "בֵין", "שֶׁלֹּא", "בְמִינוֹ.", "אִם", "הָיָה", "מְעַכֵּב", "אֶת", "הַתְּקִיעָה", "פָּסוּל.", "וְאִם", "לָאו", "כָּשֵׁר.", "רִבִּי", "נָתָן", "אוֹמֵר.", "בְּמִינוֹ", "כָשֵׁר.", "שֶׁלֹּא", "בְמִינוֹ", "פָסוּל.", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "אִם", "הָיָה", "מְעַכֵּב", "אֶת", "הַתְּקִיעָה", "פָּסוּל.", "וְאִם", "לָאו", "כָּשֵׁר.", "רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "בְשֵׁם", "רִבִּי", "זְעוּרָה.", "וְהוּא", "שֶׁסְּתָמוֹ.", "אֲבָל", "אִם", "לֹא", "סְתָמוֹ", "כָשֵׁר.", "שֶׁכָּל", "הַקּוֹלוֹת", "כְּשֵׁירִין", "בַּשּׁוֹפָר."]
abbrev valid2198 (split pieces obstructs : Bool) := !split && !pieces && !obstructs
def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context3s6p2.drop 7).take 2 = ["לָרִבִּי", "נָתָן."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context3s6p2.drop 22).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (s p o : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 8 = ["שׁוֹפָר", "שֶׁנִּסְדַּק", "וְדִיבְּקוֹ", "פָּסוּל.", "דִּיבֵּק", "שִׁיבְרֵי", "שׁוֹפָרוֹת", "פָּסוּל."]) ∧
    (valid2198 s p o = true ↔ s = false ∧ p = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 10 = ["נִיקַּב", "וּסְתָמוֹ", "אִם", "עִיכֵּב", "אֶת", "הַתְּקִיעָה", "פָּסוּל.", "וְאִם", "לָאו", "כָּשֵׁר:"]) ∧
    (valid2198 false false o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SplitGluedOrPlugged
