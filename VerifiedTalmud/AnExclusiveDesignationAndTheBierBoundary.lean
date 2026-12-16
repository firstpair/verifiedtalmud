import VerifiedTalmud.Catalog
/-! 3:1:6. Read the second clause as mixed designation. The flag records a prohibition of benefit on the ground of exclusive designation for the dead. Fix the described act before the bier. Measure in whole cubits and take outside four to mean strictly greater than four. -/
namespace Talmud.AnExclusiveDesignationAndTheBierBoundary
open Catalog

def words : List String := ["אֲבָנִים", "שֶׁחָצְבָן", "לְשֵׁם", "מֵת", "אֲסוּרוֹת", "בַּהֲנָיָיה.", "לְשֵׁם", "חַי", "וּלְשֵׁם", "מֵת", "מוּתָּרוֹת", "בַּהֲנָיָיה.", "הַזּוֹרֵק", "כְּלִי", "לִפְנֵי", "מִיטָּתוֹ", "שֶׁל", "מֶת", "לְתוֹךְ", "אַרְבַּע", "אַמּוֹת", "[שֶׁלּוֹ]", "אָסוּר", "בַּהֲנָיָיה.", "חוּץ", "לְאַרְבַּע", "אַמּוֹת", "מוּתָּר", "בַּהֲנָיָיה."]

abbrev stone1121 (dead living : Bool) := dead && !living
abbrev near1121 (distance : Nat) := distance ≤ 4

theorem textualCase (d : Bool) :
    ((words.drop 0).take 12 = ["אֲבָנִים", "שֶׁחָצְבָן", "לְשֵׁם", "מֵת", "אֲסוּרוֹת", "בַּהֲנָיָיה.", "לְשֵׁם", "חַי", "וּלְשֵׁם", "מֵת", "מוּתָּרוֹת", "בַּהֲנָיָיה."]) ∧
    (stone1121 d false ≠ stone1121 d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Nat) :
    ((words.drop 12).take 17 = ["הַזּוֹרֵק", "כְּלִי", "לִפְנֵי", "מִיטָּתוֹ", "שֶׁל", "מֶת", "לְתוֹךְ", "אַרְבַּע", "אַמּוֹת", "[שֶׁלּוֹ]", "אָסוּר", "בַּהֲנָיָיה.", "חוּץ", "לְאַרְבַּע", "אַמּוֹת", "מוּתָּר", "בַּהֲנָיָיה."]) ∧
    (near1121 d ∧ ¬ near1121 (d+1) ↔ d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold near1121
  omega

end Talmud.AnExclusiveDesignationAndTheBierBoundary
