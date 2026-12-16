import VerifiedTalmud.Catalog
/-! 1:4:9. Hold the types of loaves fixed. For personal sacrificial use the dedication controls. A possible buyer elsewhere does not turn that batch into market stock. Compare the stated immediate rule with a rule that would wait for an actual sale. For market goods with a possible buyer they differ exactly before sale. -/
namespace Talmud.TheMarketForThanksgivingLoaves
open Catalog

def words : List String := ["חַלּוֹת", "תּוֹדָה", "וּרְקִיקֵי", "נָזִיר", "עֲשָׂאָן", "לְעַצְמוֹ", "פָטוּר", "דִּכְתִיב", "רֵאשִׁית", "עֲרִיסוֹתֵיכֶם", "וְלֹא", "שֶׁלָּהֶקְדֵּשׁ.", "לִמְכּוֹר", "בַּשּׁוּק", "חַיָיב.", "לֹא", "בְדַעְתּוֹ", "הַדָּבָר", "תָּלוּי.", "בְּדַעַת", "הַלְּקוּחוֹת", "הַדָּבָר", "תָּלוּי.", "שֶׁמָּא", "יִמְצָא", "הַלְּקוּחוֹת", "וְנִטְבְּלוּ", "מִיַּד."]

abbrev obligation1033 (market buyerPossible : Bool) := market && buyerPossible

theorem textualCase (b : Bool) :
    ((words.drop 0).take 7 = ["חַלּוֹת", "תּוֹדָה", "וּרְקִיקֵי", "נָזִיר", "עֲשָׂאָן", "לְעַצְמוֹ", "פָטוּר"] ∧
     (words.drop 8).take 4 = ["רֵאשִׁית", "עֲרִיסוֹתֵיכֶם", "וְלֹא", "שֶׁלָּהֶקְדֵּשׁ."]) ∧
    (obligation1033 false b = false ∧ (obligation1033 true b = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (sold : Bool) :
    ((words.drop 12).take 3 = ["לִמְכּוֹר", "בַּשּׁוּק", "חַיָיב."] ∧
     (words.drop 19).take 9 = ["בְּדַעַת", "הַלְּקוּחוֹת", "הַדָּבָר", "תָּלוּי.", "שֶׁמָּא", "יִמְצָא", "הַלְּקוּחוֹת", "וְנִטְבְּלוּ", "מִיַּד."]) ∧
    (obligation1033 true true ≠ (obligation1033 true true && sold) ↔ sold = false) := by
  refine ⟨by decide, ?_⟩
  cases sold <;> decide

end Talmud.TheMarketForThanksgivingLoaves
