import VerifiedTalmud.Catalog
/-! 1:5:1. For the listed plants, hold the remaining roofing requirements fixed and test the two remedies. Use the conjunction in the positive clause. Failure of either requirement defeats that test. -/
namespace Talmud.VinesAndTheRoofingMaterial
open Catalog

def words : List String := ["משנה:", "הִדְלָה", "עָלֶיהָ", "אֶת", "הַגֶּפֶן", "אֶת", "הַדְּלַעַת", "וְאֶת", "הַקִּיסּוֹס", "וְסִיכֵּךְ", "עַל", "גַּבָּן", "פְּסוּלָה.", "אִם", "הָיָה", "הַסִּיכּוּךְ", "הַרְבֵּה", "מֵהֶן", "אוֹ", "שֶׁקְּצָצָן", "כְּשֵׁירָה.", "וְזֶה", "הַכְּלָל", "דָּבָר", "שֶׁהוּא", "מְקַבֵּל", "טוּמְאָה", "וְאֵין", "גִּידּוּלָיו", "מִן", "הָאָרֶץ", "אֵין", "מְסַכְּכִין", "בּוֹ.", "וְכָל", "דָּבָר", "שֶׁאֵינוֹ", "מְקַבֵּל", "טוּמְאָה", "וְגִידּוּלוֹ", "מִן", "הָאָרֶץ", "מְסַכְּכִין", "בּוֹ:"]

abbrev qualified1215 (moreRoof cut : Bool) := moreRoof || cut
abbrev material1215 (susceptible grows : Bool) := !susceptible && grows

theorem textualCase (m c : Bool) :
    ((words.drop 13).take 8 = ["אִם", "הָיָה", "הַסִּיכּוּךְ", "הַרְבֵּה", "מֵהֶן", "אוֹ", "שֶׁקְּצָצָן", "כְּשֵׁירָה."]) ∧
    (qualified1215 m c = false ↔ m = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (s g : Bool) :
    ((words.drop 34).take 10 = ["וְכָל", "דָּבָר", "שֶׁאֵינוֹ", "מְקַבֵּל", "טוּמְאָה", "וְגִידּוּלוֹ", "מִן", "הָאָרֶץ", "מְסַכְּכִין", "בּוֹ:"]) ∧
    (material1215 s g = false ↔ s = true ∨ g = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.VinesAndTheRoofingMaterial
