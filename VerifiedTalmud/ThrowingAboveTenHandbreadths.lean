import VerifiedTalmud.Catalog
/-! 11:3:1. The flag says whether below ten. Like on ground. -/
namespace Talmud.ThrowingAboveTenHandbreadths
open Catalog

def words : List String := ["משנה:", "הַזּוֹרֵק", "אַרְבַּץ", "אַמּוֹת", "בַּכּוֹתֶל", "לְמַעְלָה", "מֵעֲשָׂרָה", "טְפָחִים", "כְּזוֹרֵק", "בָּאֲוִיר", "לְמַטָּה", "מֵעֲשָׂרָה", "טְפָחִים", "כְּזוֹרֵק", "בָּאָרֶץ", "וְהַזּוֹרֵק", "בָּאָרֶץ", "אַרְבַּע", "אַמּוֹת", "חַיָיב.", "זָרַק", "לְתוֹךְ", "אַרְבַּע", "אַמּוֹת", "וְנִתְגַּלְגֵּל", "חוּץ", "לְאַרְבַּע", "אַמּוֹת", "פָּטוּר.", "חוּץ", "לְאַרְבַּע", "אַמּוֹת", "וְנִתְגַּלְגֵּל", "לְתוֹךְ", "אַרְבַּע", "אַמּוֹת", "חַיָיב:"]

abbrev liable4257 (below : Bool) : Bool := below

theorem textualCase  :
    ((words.drop 1).take 9 = ["הַזּוֹרֵק", "אַרְבַּץ", "אַמּוֹת", "בַּכּוֹתֶל", "לְמַעְלָה", "מֵעֲשָׂרָה", "טְפָחִים", "כְּזוֹרֵק", "בָּאֲוִיר"]) ∧
    (liable4257 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["לְמַטָּה", "מֵעֲשָׂרָה", "טְפָחִים", "כְּזוֹרֵק", "בָּאָרֶץ"]) ∧
    (liable4257 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThrowingAboveTenHandbreadths
