import VerifiedTalmud.Catalog
/-! 3:1:13. Use only the two field arrangements described. The first coordinate records absence of the robbery objection. The cleared-floor presumption removes Great Heave while leaving tithes due. The second and third coordinates track these separately. -/
namespace Talmud.ScatteredGrainAndTheClearedFloor
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "דָּבָר", "שֶׁאֵין", "לוֹ", "גוֹרֶן", "אֲבָל", "דָּבָר", "שֶׁיֵּשׁ", "לוֹ", "גוֹרֶן", "מַפְרִישִׁין", "תְּרוּמַת", "מַעֲשֵׂר", "וְאֵין", "צָרִיךְ", "לְהַפְרִישׁ", "תְּרוּמָה", "גְדוֹלָה.", "כְּהָדָא", "דְתַנֵּי", "מָצָא", "פֵּירוֹת", "מְמוּרָחִין", "בַּשָּׂדֵה", "מְכוּנָּסִין", "אֲסוּרִין", "מִשּׁוּם", "גֶּזֶל.", "מְפוּזָרִין", "מוּתָּרִין", "מִשּׁוּם", "גֶּזֶל.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "חַיָיבִין", "בְּמַעְשְׂרוֹת", "וּפְטוּרִין", "מִתְּרוּמָה", "גְדוֹלָה.", "שֶׁאֵי", "אֶפְשַׁר", "לְגוֹרֶן", "שֶׁתֵּיעָקֵר", "אֶלָּא", "אִם", "כֵּן", "נִתְרְמָה."]

abbrev grain1109 (heaped : Bool) := (!heaped, true, false)

theorem textualCase (h : Bool) :
    ((words.drop 21).take 12 = ["מָצָא", "פֵּירוֹת", "מְמוּרָחִין", "בַּשָּׂדֵה", "מְכוּנָּסִין", "אֲסוּרִין", "מִשּׁוּם", "גֶּזֶל.", "מְפוּזָרִין", "מוּתָּרִין", "מִשּׁוּם", "גֶּזֶל."]) ∧
    ((grain1109 h).1 = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 33).take 17 = ["בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "חַיָיבִין", "בְּמַעְשְׂרוֹת", "וּפְטוּרִין", "מִתְּרוּמָה", "גְדוֹלָה.", "שֶׁאֵי", "אֶפְשַׁר", "לְגוֹרֶן", "שֶׁתֵּיעָקֵר", "אֶלָּא", "אִם", "כֵּן", "נִתְרְמָה."]) ∧
    ((grain1109 h).2 = (true,false) ∧ (grain1109 h).2 = (grain1109 (!h)).2) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ScatteredGrainAndTheClearedFloor
