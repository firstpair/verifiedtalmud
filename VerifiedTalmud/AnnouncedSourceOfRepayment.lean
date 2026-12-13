import VerifiedTalmud.Catalog
/-! 5:1:7. In comparing the teachings cited for Rabbi Yoḥanan and Rabbi Yonatan, one forbids explicitly asking the creditor to wait for a named sale. The other describes payment after the sale. The distinction tracks the announcement, without deriving a general ruling on proceeds. The support for Rabbi Yoḥanan precedes the instruction about waiting. The support for Rabbi Yonatan follows it. Both use the same introductory formula. -/
namespace Talmud.AnnouncedSourceOfRepayment
open Catalog

def words : List String := ["אַסִּי", "אָמַר.", "דְּמֵי", "יַיִן", "נֶסֶךְ", "בְּיַד", "גּוֹי", "אָסוּר.", "דְּמֵי", "עֲבוֹדָה", "זָרָה", "בְיַד", "גּוֹי.", "רִבִּי", "יוֹנָתָן", "אָמַר.", "מוּתָּר.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אָסוּר.", "מַתְנִיתָא", "מְסַיְיעָה", "לְדֵין", "וּמַתְנִיתָא", "מְסַיְיעָה", "לְדֵין.", "מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "יוֹחָנָן.", "גּוֹי", "שֶׁהָיָה", "חַיָיב", "מָעוֹת", "לְיִשְׂרָאֵל.", "לֹא", "יֹאמַר", "לוֹ.", "הַמְתֵּן", "עַד", "שֶׁאֶמְכּוֹר", "יַיִן", "נֶסֶךְ", "עַד", "שֶׁאֶמְכּוֹר", "עֲבוֹדָה", "זָרָה", "וְאֶתֵּן", "לְךָ.", "אֲנֵי", "אוֹמֵר.", "שֶׁמָּא", "הֶחֱלִיף.", "מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "יוֹנָתָן.", "גּוֹי", "שֶׁהָיָה", "חַיָיב", "מָעוֹת", "לְיִשְׂרָאֵל", "הֲרֵי", "זֶה", "מוֹכֵר", "יַיִן", "נֶסֶך", "וְנוֹתֵן", "לוֹ.", "עֲבוֹדָה", "זָרָה", "וְנוֹתֵן", "לוֹ.", "מִפְּנֵי", "מַרְאִית", "הָעַיִן."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 13).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 36).take 14 = ["לֹא", "יֹאמַר", "לוֹ.", "הַמְתֵּן", "עַד", "שֶׁאֶמְכּוֹר", "יַיִן", "נֶסֶךְ", "עַד", "שֶׁאֶמְכּוֹר", "עֲבוֹדָה", "זָרָה", "וְאֶתֵּן", "לְךָ."] ∧
     (words.drop 63).take 11 = ["הֲרֵי", "זֶה", "מוֹכֵר", "יַיִן", "נֶסֶך", "וְנוֹתֵן", "לוֹ.", "עֲבוֹדָה", "זָרָה", "וְנוֹתֵן", "לוֹ."]) ∧
    ((words.drop 27 |>.take 27).contains "הַמְתֵּן" = true ∧ (words.drop 54).contains "הַמְתֵּן" = false ∧ (words.drop 54).count "וְנוֹתֵן" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 27).take 4 = ["מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "יוֹחָנָן."] ∧
     (words.drop 54).take 4 = ["מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "יוֹנָתָן."] ∧
     (words.drop 74).take 3 = ["מִפְּנֵי", "מַרְאִית", "הָעַיִן."]) ∧
    ((words.drop 27).take 3 = (words.drop 54).take 3 ∧ words[30]? ≠ words[57]? ∧ words.idxOf "הַמְתֵּן" = 39) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnnouncedSourceOfRepayment
