import VerifiedTalmud.Catalog
/-! 3:1:9. In Rabbi Yona’s two preliminary cases, the usual exemption and the exemption limited to individual olives part ways only for a group of olives. An exemption for eating one at a time alone cannot determine which test governs the weeder. Only an exemption after grouping would identify the broader test among these two. -/
namespace Talmud.YonaAndTheOliveWorker
open Catalog

def words : List String := ["תַּנֵּי", "דְּבֵית", "רִבִּי", "אוֹכֵל", "כְּדַרְכּוֹ", "וּפָטוּר.", "רִבִּי", "יוֹנָה", "בָּעֵי", "מַה", "נָן", "קַיָימִין", "אִם", "בְּשֶׁשְּׂכָרוֹ", "לַעֲשוֹת", "עִמּוֹ", "בַּזֵּתִים", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁהוּא", "אוֹכֵל", "כְּדַרְכּוֹ", "וּפָטוּר.", "וְאִם", "שֶׁשְּׂכָרוֹ", "לַעֲשׂוֹת", "עִמּוֹ", "בְּגוּפָן", "שֶׁל", "זֵיתִים", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁהוּא", "אוֹכֵל", "אַחַת", "אַחַת", "וּפָטוּר", "וְאִם", "צֵירַף", "חַיָיב.", "אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בְּשֶׁשְּׂכָרוֹ", "לְנַכֵּשׁ", "עִמּוֹ", "בַּזֵּתִים.", "מִן", "דְּבַתְרָהּ", "לְנַכֵּשׁ", "בַּבְּצָלִים", "אָמַר", "לוֹ", "עַל", "מְנַת", "לוֹכַל", "יָרָק", "מְקָרְטֵם", "עָלֶה", "עָלֶה", "וְאוֹכֵל", "וְאִם", "צֵירַף", "חַיָיב."]

def exempt (ordinary grouped : Bool) := ordinary || !grouped

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 17).take 7 = ["כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁהוּא", "אוֹכֵל", "כְּדַרְכּוֹ", "וּפָטוּר."] ∧
     (words.drop 35).take 7 = ["אוֹכֵל", "אַחַת", "אַחַת", "וּפָטוּר", "וְאִם", "צֵירַף", "חַיָיב."]) ∧
    (exempt true g ≠ exempt false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 42).take 8 = ["אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בְּשֶׁשְּׂכָרוֹ", "לְנַכֵּשׁ", "עִמּוֹ", "בַּזֵּתִים."] ∧
     (words.drop 60).take 7 = ["מְקָרְטֵם", "עָלֶה", "עָלֶה", "וְאוֹכֵל", "וְאִם", "צֵירַף", "חַיָיב."]) ∧
    (exempt o false = true ∧ (exempt o true = true ↔ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.YonaAndTheOliveWorker
