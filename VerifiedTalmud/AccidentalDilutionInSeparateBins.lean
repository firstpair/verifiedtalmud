import VerifiedTalmud.Catalog
/-! 4:8:7. The flags denote successive sufficient accidental additions. Count the lifting acts required for the single seah that entered an unknown bin. The second bin needs its own dilution, but the first lifting is credited. Exchanging the order leaves the total unchanged. -/
namespace Talmud.AccidentalDilutionInSeparateBins
open Catalog

def words : List String := ["אַתְּ", "אָמַר", "קוּפּוֹת", "מַעֲלוֹת", "וּמְגוֹרוֹת", "אֵינָן", "מַעֲלוֹת.", "הֵיךְ", "עֲבִידָא", "שְׁתֵּי", "מְגוֹרוֹת", "בִּשְׁתֵּי", "עֲלִיּוֹת", "וְנָפְלָה", "סְאָה", "תְרוּמָה", "לְתוֹךְ", "אַחַת", "מֵהֶן", "שְׁתֵּיהֶן", "אֲסוּרוֹת.", "רִיבָה", "עַל", "אַחַת", "מֵהֶן", "וּבְטָלָהּ", "שׁוֹגֵג", "מַעֲלֶה", "וּמַתִּיר", "וְהַשְּׁנִיָיה", "לִכְשֶׁיִּרְבֶּה", "לָהּ", "שׁוֹגֵג", "הִיא", "מוּתֶּרֶת", "וְאֵינָהּ", "צְרִיכָה", "עֲלִיָיה", "שֶׁכְּבָר", "עָלְתָה", "תְרוּמָה."]

abbrev lifts71 (first second : Bool) := first.toNat + (second && !first).toNat

theorem textualCase (later : Bool) :
    ((words.drop 9).take 4 = ["שְׁתֵּי", "מְגוֹרוֹת", "בִּשְׁתֵּי", "עֲלִיּוֹת"] ∧
     (words.drop 19).take 2 = ["שְׁתֵּיהֶן", "אֲסוּרוֹת."] ∧
     (words.drop 21).take 8 = ["רִיבָה", "עַל", "אַחַת", "מֵהֶן", "וּבְטָלָהּ", "שׁוֹגֵג", "מַעֲלֶה", "וּמַתִּיר"]) ∧
    (lifts71 false false = 0 ∧ lifts71 true later = 1) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem consequence (x y : Bool) :
    ((words.drop 29).take 12 = ["וְהַשְּׁנִיָיה", "לִכְשֶׁיִּרְבֶּה", "לָהּ", "שׁוֹגֵג", "הִיא", "מוּתֶּרֶת", "וְאֵינָהּ", "צְרִיכָה", "עֲלִיָיה", "שֶׁכְּבָר", "עָלְתָה", "תְרוּמָה."]) ∧
    (lifts71 x y ≤ 1 ∧ lifts71 x y = lifts71 y x) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.AccidentalDilutionInSeparateBins
