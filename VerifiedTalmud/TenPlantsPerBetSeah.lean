import VerifiedTalmud.Catalog
/-! 3:1:3. The flags say whether one follows Shammai and whether spaced. Shammai treat as spaced, Hillel as dense. -/
namespace Talmud.TenPlantsPerBetSeah
open Catalog

def words : List String := ["מַה", "נָן", "קַיָימִין.", "אִי", "בִּמְרוּוָחִין", "אַף", "בֵּית", "שַׁמַּאי", "מוֹדֵיי", "שֶׁהוּא", "נוֹתֵן", "פֵּיאָה", "מֵאֶחָד", "עַל", "הַכֹּל.", "אִם", "בִּרְצוּפִין", "אַף", "בֵּית", "הִלֵּל", "מוֹדוּ", "שֶׁהוּא", "נוֹתֵן", "פֵּיאָה", "מִכָּל", "אֶחָד", "וְאֶחָד.", "אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בִּנְטוּעִין", "מַטַּע", "עֶשֶׂר", "לְבֵית", "סְאָה.", "בֵּית", "שַׁמַּאי", "עָבְדִין", "לוֹן", "כִּמְרוּוָחִין.", "וּבֵית", "הִלֵּל", "עָבְדִין", "לוֹן", "כִּרְצוּפִין."]

abbrev onePeah3234 (shammai spaced : Bool) : Bool := spaced || shammai

theorem textualCase  :
    ((words.drop 3).take 12 = ["אִי", "בִּמְרוּוָחִין", "אַף", "בֵּית", "שַׁמַּאי", "מוֹדֵיי", "שֶׁהוּא", "נוֹתֵן", "פֵּיאָה", "מֵאֶחָד", "עַל", "הַכֹּל."]) ∧
    (onePeah3234 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 10 = ["בֵּית", "שַׁמַּאי", "עָבְדִין", "לוֹן", "כִּמְרוּוָחִין.", "וּבֵית", "הִלֵּל", "עָבְדִין", "לוֹן", "כִּרְצוּפִין."]) ∧
    (onePeah3234 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenPlantsPerBetSeah
