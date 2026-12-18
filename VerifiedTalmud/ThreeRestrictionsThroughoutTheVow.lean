import VerifiedTalmud.Catalog
/-! 6:1:2. Track only the three listed kinds. The flags stand for otherwise qualifying acts. No quantities or penalties are inferred. Hold the acts fixed and compare dates inside and outside the vow for these restrictions alone. -/
namespace Talmud.ThreeRestrictionsThroughoutTheVow
open Catalog

def words : List String := ["הלכה:", "שְׁלֹשָׁה", "מִינִין", "אֲסוּרִין", "בַּנָּזִיר", "כול׳.", "הַטּוּמְאָה.", "דִּכְתִיב", "כָּל", "יְמֵי", "הַזִּירוֹ", "לַיי", "עַל", "נֶפֶשׁ", "מֵת", "לֹא", "יָבֹא.", "תִּגְלַחַת.", "דִּכְתִיב", "כָּל", "יְמֵי", "נֶדֶר", "נִזְרוֹ", "תַּעַר", "לא", "יַעֲבֹר", "עַל", "רֹאשׁוֹ.", "הַיּוֹצֵא", "מִן", "הַגֶּפֶן.", "דִּכְתִיב", "כָּל", "יְמֵי", "נִזְרוֹ", "מִכָּל", "אֲשֶׁר", "יֵעָשֶׂה", "מִגֶּפֶן", "הַיַּיִן", "וגו׳."]

abbrev restrictions1801 (active corpse shave vine : Bool) := (active && corpse, active && shave, active && vine)

theorem textualCase (c s v : Bool) :
    ((words.drop 6).take 11 = ["הַטּוּמְאָה.", "דִּכְתִיב", "כָּל", "יְמֵי", "הַזִּירוֹ", "לַיי", "עַל", "נֶפֶשׁ", "מֵת", "לֹא", "יָבֹא."] ∧
     (words.drop 17).take 11 = ["תִּגְלַחַת.", "דִּכְתִיב", "כָּל", "יְמֵי", "נֶדֶר", "נִזְרוֹ", "תַּעַר", "לא", "יַעֲבֹר", "עַל", "רֹאשׁוֹ."] ∧
     (words.drop 28).take 13 = ["הַיּוֹצֵא", "מִן", "הַגֶּפֶן.", "דִּכְתִיב", "כָּל", "יְמֵי", "נִזְרוֹ", "מִכָּל", "אֲשֶׁר", "יֵעָשֶׂה", "מִגֶּפֶן", "הַיַּיִן", "וגו׳."]) ∧
    (restrictions1801 true c s v = (false,false,false) ↔ c = false ∧ s = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases v <;> decide

theorem consequence (c s v : Bool) :
    ((words.drop 8).take 4 = ["כָּל", "יְמֵי", "הַזִּירוֹ", "לַיי"] ∧
     (words.drop 19).take 4 = ["כָּל", "יְמֵי", "נֶדֶר", "נִזְרוֹ"] ∧
     (words.drop 32).take 3 = ["כָּל", "יְמֵי", "נִזְרוֹ"]) ∧
    (restrictions1801 true c s v ≠ restrictions1801 false c s v ↔ c = true ∨ s = true ∨ v = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases v <;> decide

end Talmud.ThreeRestrictionsThroughoutTheVow
