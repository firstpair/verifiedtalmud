import VerifiedTalmud.Catalog
/-! 7:5:12. Rabbi Yona limits the contrast transmitted in Rabbi Yoḥanan’s name to Jerusalem. The recorded exemption of Rabbi Meir and obligation of Rabbi Yehuda differ exactly inside that scope. Outside it this report gives neither ruling. In this partial account only the Jerusalem case under Rabbi Meir gives an express exemption. Silence outside Jerusalem cannot serve as evidence for it. -/
namespace Talmud.TitheDoughInJerusalem
open Catalog

def words : List String := ["רִבִּי", "בָּא", "רִבִּי", "חִיָיא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "עִיסַּת", "מַעֲשֵׂר", "שֵׁנִי", "בִּירוּשָׁלַםִ", "כְּרִבִּי", "מֵאִיר", "פְּטוּרָה", "מִן", "הַחַלָּה", "כְּרִבִּי", "יוּדָה", "חַיֶיבֶת", "בְּחַלָּה.", "אָמַר", "רִבִּי", "יוֹנָה", "לֹא", "אָמְרוּ", "אֶלָּא", "בִּירוּשָׁלַםִ", "אֲבָל", "בִּגְבוּלִין", "לֹא."]

def reported (inCity meir : Bool) : Option Bool := if inCity then some (!meir) else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["כְּרִבִּי", "מֵאִיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["כְּרִבִּי", "יוּדָה"]) else
  if p = «rabbi-yonah» then decide ((words.drop 21).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 7).take 13 = ["עִיסַּת", "מַעֲשֵׂר", "שֵׁנִי", "בִּירוּשָׁלַםִ", "כְּרִבִּי", "מֵאִיר", "פְּטוּרָה", "מִן", "הַחַלָּה", "כְּרִבִּי", "יוּדָה", "חַיֶיבֶת", "בְּחַלָּה."] ∧
     (words.drop 23).take 7 = ["לֹא", "אָמְרוּ", "אֶלָּא", "בִּירוּשָׁלַםִ", "אֲבָל", "בִּגְבוּלִין", "לֹא."]) ∧
    (reported c true ≠ reported c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 16).take 4 = ["כְּרִבִּי", "יוּדָה", "חַיֶיבֶת", "בְּחַלָּה."] ∧
     (words.drop 27).take 3 = ["אֲבָל", "בִּגְבוּלִין", "לֹא."]) ∧
    (reported c m = some false ↔ c = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.TitheDoughInJerusalem
