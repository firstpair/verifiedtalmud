import VerifiedTalmud.Catalog
/-! 3:6:7. Read the second clause as mixed designation. Include stones for the living alone as an unrestricted baseline. Hold fixed that the object was thrown before the bier. Use whole cubits and a strict interior for this model. The endpoint convention is an assumption. -/
namespace Talmud.TwoBoundariesForFuneraryUse
open Catalog

def words : List String := ["אֲבָנִים", "שֶׁחָצְבָן", "לְשֵׁם", "מֵת", "אֲסוּרִין", "בַּהֲנָיָיה.", "לְשֵׁם", "חַי", "וּלְשֵׁם", "מֵת", "מוּתָּרִין", "בַּהֲנָיָיה.", "הַזּוֹרֵק", "כְּלִי", "לִפְנֵי", "מִיטָּתוֹ", "שֶׁל", "מֶת", "לְתוֹךְ", "אַרְבַּע", "אַמּוֹת", "אָסוּר", "בַּהֲנָיָיה.", "כָּל", "חוּץ", "לְאַרְבַּע", "אַמּוֹת", "מוּתָּר", "בַּהֲנָיָיה."]

abbrev stone1861 (dead living : Bool) := dead && !living
abbrev vessel1861 (distance : Nat) := distance < 4

theorem textualCase (d : Bool) :
    ((words.drop 0).take 6 = ["אֲבָנִים", "שֶׁחָצְבָן", "לְשֵׁם", "מֵת", "אֲסוּרִין", "בַּהֲנָיָיה."] ∧
     (words.drop 6).take 6 = ["לְשֵׁם", "חַי", "וּלְשֵׁם", "מֵת", "מוּתָּרִין", "בַּהֲנָיָיה."]) ∧
    (stone1861 d false ≠ stone1861 d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (n : Nat) :
    ((words.drop 18).take 11 = ["לְתוֹךְ", "אַרְבַּע", "אַמּוֹת", "אָסוּר", "בַּהֲנָיָיה.", "כָּל", "חוּץ", "לְאַרְבַּע", "אַמּוֹת", "מוּתָּר", "בַּהֲנָיָיה."]) ∧
    ((vessel1861 n ∧ ¬ vessel1861 (n+1)) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold vessel1861
  omega

end Talmud.TwoBoundariesForFuneraryUse
