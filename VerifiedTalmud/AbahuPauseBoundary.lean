import VerifiedTalmud.Catalog
/-! 2:1:13. Use a single unit for the interruption and the time needed to read the entire Shema. Consider only this ground for failure. Compare two estimates of the time to read the entire Shema in Rabbi Abahu’s case. Equality reaches the threshold. -/
namespace Talmud.AbahuPauseBoundary
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן", "בְּגִין", "דַּאֲנָא", "קָרֵי", "שְׁמַע", "וְעָבַר", "בִּמְבוּאוֹת", "הַמְּטוּנָּפוֹת", "וּמַפְסִק", "נְפִיק", "אֲנָא", "יְדֵי", "חוֹבָתִי.", "אָמַר", "לֵיהּ", "אַבָּהוּ", "בְנִי", "אִם", "מַפְסִיק", "אַתְּ", "כְּדֵי", "לִקְרוֹת", "אֶת", "כּוּלָּהּ", "לֹא", "יָצָאת", "יְדֵי", "חוֹבָתָךְ."]

def longPause (pause whole : Nat) := whole ≤ pause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (pause whole extra : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 11 = ["אִם", "מַפְסִיק", "אַתְּ", "כְּדֵי", "לִקְרוֹת", "אֶת", "כּוּלָּהּ", "לֹא", "יָצָאת", "יְדֵי", "חוֹבָתָךְ."]) ∧
    (pause < whole → (longPause (pause + extra) whole ↔ whole - pause ≤ extra)) := by
  refine ⟨by decide, ?_⟩
  unfold longPause
  omega

theorem consequence (pause fast slow : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["וְעָבַר", "בִּמְבוּאוֹת", "הַמְּטוּנָּפוֹת", "וּמַפְסִק"]) ∧
    ((longPause pause fast ∧ ¬ longPause pause slow) ↔ fast ≤ pause ∧ pause < slow) := by
  refine ⟨by decide, ?_⟩
  unfold longPause
  omega

end Talmud.AbahuPauseBoundary
