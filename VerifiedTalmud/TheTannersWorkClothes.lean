import VerifiedTalmud.Catalog
/-! 1:2:6. Use dressing in work clothes as the operative start in the tannery discussion. The preceding mishna distinguishes beginning a task from interrupting it. Hold entry fixed while testing the proposed qualification. This does not decide the separate interruption rule for Shema. -/
namespace Talmud.TheTannersWorkClothes
open Catalog

def words : List String := ["וְלֹא", "לַבּוּרְסְקִי.", "אִיתָא", "חֲמִי.", "בְּדֵילִין", "מִמִּי", "שֶׁרֵיחוֹ", "רַע.", "וְאַתְּ", "אֲמַר", "הָכֵין.", "לָא", "אַתְיָא", "דְלָא", "מִשֶּׁיִתְלַבִֵּשׁ", "בִּגְדֵּי", "אוּמְנָתוֹ."]

abbrev begun1177 (_entered dressed : Bool) := dressed

theorem textualCase (d : Bool) :
    ((words.drop 0).take 2 = ["וְלֹא", "לַבּוּרְסְקִי."] ∧
     (words.drop 11).take 6 = ["לָא", "אַתְיָא", "דְלָא", "מִשֶּׁיִתְלַבִֵּשׁ", "בִּגְדֵּי", "אוּמְנָתוֹ."]) ∧
    (begun1177 true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 4).take 7 = ["בְּדֵילִין", "מִמִּי", "שֶׁרֵיחוֹ", "רַע.", "וְאַתְּ", "אֲמַר", "הָכֵין."] ∧
     (words.drop 11).take 6 = ["לָא", "אַתְיָא", "דְלָא", "מִשֶּׁיִתְלַבִֵּשׁ", "בִּגְדֵּי", "אוּמְנָתוֹ."]) ∧
    (begun1177 true d ≠ true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheTannersWorkClothes
