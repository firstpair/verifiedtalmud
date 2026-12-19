import VerifiedTalmud.Catalog
/-! 12:2:4. Read the question with the mishnah. Removing even a small amount of grass can improve the ground. For animal feed require enough for a kid’s mouthful. Compare with ground improvement for the very same gathering. -/
namespace Talmud.TwoMeasuresForGrass
open Catalog

def words : List String := ["לָמָּהָ", "לִי", "לְתַקֵּן", "כָּל", "שֶׁהוּא.", "לָמָּה", "לִי", "כִּמְלוֹא", "פִי", "גְדִי."]

def context12s2p1 : List String := ["משנה:", "הַחוֹרֵשׁ", "כָּל", "שֶׁהוּא", "הַמְנַכֵּשׁ", "וְהַמְקַרְסֵם", "וְהַמְזָרֵד", "כָּל", "שֶׁהוּא", "חַיָיב.", "הַמְלַקְּט", "עֵצִים", "לְתַקֵּן", "כָּל", "שֶׁהֵן.", "אִם", "לְהַסִּיק", "כְּדֵי", "לְבַשֵּׁל", "בֵּיצָה", "קַלָּה.", "הַמְלַקֵּט", "עֲשָׂבִים", "לְתַקֵּן", "כָּל", "שֶׁהֶן", "אִם", "לַבְּהֵמָה", "כִּמְלוֹא", "פִי", "גְדִי:"]
def reaches (ground positive mouthful : Bool) := positive && (ground || mouthful)

theorem textualCase (someGrass full : Bool) :
    ((words.drop 0).take 5 = ["לָמָּהָ", "לִי", "לְתַקֵּן", "כָּל", "שֶׁהוּא."]) ∧
    (((context12s2p1.drop 21).take 5 = ["הַמְלַקֵּט", "עֲשָׂבִים", "לְתַקֵּן", "כָּל", "שֶׁהֶן"]) ∧ (reaches true someGrass full = someGrass)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases someGrass <;> cases full <;> decide

theorem consequence (amount full : Bool) :
    ((words.drop 5).take 5 = ["לָמָּה", "לִי", "כִּמְלוֹא", "פִי", "גְדִי."]) ∧
    (((context12s2p1.drop 26).take 4 = ["אִם", "לַבְּהֵמָה", "כִּמְלוֹא", "פִי"]) ∧ (reaches true amount full ≠ reaches false amount full ↔ amount = true ∧ full = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases amount <;> cases full <;> decide

end Talmud.TwoMeasuresForGrass
