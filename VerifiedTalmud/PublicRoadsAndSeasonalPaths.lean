import VerifiedTalmud.Catalog
/-! 2:1:8. In the stated comparison even the public road lacks the separating force of a fence. Treat the path criterion separately from the orchard rule. The summer-only path fails because winter continuity is missing. -/
namespace Talmud.PublicRoadsAndSeasonalPaths
open Catalog

def words : List String := ["נִתְכַּוֵון", "דְּתַנֵּינָן", "דֶּרֶךְ", "הַיָּחִיד", "וְדֶרֶךְ", "הָרַבִּים", "מַה", "צוּרְכָה", "אֲנָא", "מֵימַר", "לָךְ", "אֲפִילוּ", "דֶּרֶךְ", "הָרַבִּים", "אֵינוֹ", "מַפְסִיק", "לְאִילָּן", "אֶלָּא", "גֶּדֶֶר.", "מִכֵּיוָן", "דְּתַנֵּינָן", "שְׁבִיל", "הַיָּחִיד", "שְׁבִיל", "הָרַבִּים", "מַה", "צוּרְכָא", "לְהוֹצִיא", "אֶת", "הַקָּבוּעַ", "בִּימוֹת", "הַחַמָּה", "וְאֵינוֹ", "קָבוּעַ", "בִּימוֹת", "הַגְּשָׁמִים."]

abbrev tree406 (fence : Bool) := fence
abbrev path406 (summer winter : Bool) := summer && winter

theorem textualCase  :
    ((words.drop 11).take 8 = ["אֲפִילוּ", "דֶּרֶךְ", "הָרַבִּים", "אֵינוֹ", "מַפְסִיק", "לְאִילָּן", "אֶלָּא", "גֶּדֶֶר."]) ∧
    (tree406 false = false ∧ tree406 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 27).take 9 = ["לְהוֹצִיא", "אֶת", "הַקָּבוּעַ", "בִּימוֹת", "הַחַמָּה", "וְאֵינוֹ", "קָבוּעַ", "בִּימוֹת", "הַגְּשָׁמִים."]) ∧
    (path406 true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.PublicRoadsAndSeasonalPaths
