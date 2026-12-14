import VerifiedTalmud.Catalog
/-! 1:2:8. Consider only candidates outside the fallen and fully ripe cases, applying the Caesarean requirement of suitability for eating. This does not disqualify ripe fruit in general. Hold both limiting cases fixed and vary only the eating criterion. -/
namespace Talmud.DatesEatingCriterion
open Catalog

def words : List String := ["הַתְּמָרִים", "מִשֶׁיַטִּילוּ", "שְׂאוֹר.", "רִבִּי", "חִיָיה", "בַּר", "וָוא", "אָמַר", "מִשֶּׁתִּימָּלֵא", "הַחֶרֶץ.", "רִבִּי", "יוֹנָה", "בָּעֵי", "מַה", "נָן", "קַיָימִין", "אִם", "בְּשֶׁיִּתְמַלֵּא", "הַחֶרֶץ", "נוֹבֶלֶת", "הִיא.", "אִם", "מִשֶּׁתִּפְרוֹשׁ", "גַּרְעִינָהּ", "מִתּוֹךְ", "הָאוֹכֶל", "בְּשֵׁילָה", "הִיא", "כָל", "צוֹרְכָהּ.", "רַבָּנָן", "דְּקֵיסָרִין", "אָמְרֵי", "וְיִהְיוּ", "יָפוֹת", "לָאֲכִילָה."]

abbrev disputed (fallen fullyRipe edible : Bool) := edible && !fallen && !fullyRipe

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 11).take 1 = ["יוֹנָה"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 16).take 5 = ["אִם", "בְּשֶׁיִּתְמַלֵּא", "הַחֶרֶץ", "נוֹבֶלֶת", "הִיא."] ∧
     (words.drop 21).take 9 = ["אִם", "מִשֶּׁתִּפְרוֹשׁ", "גַּרְעִינָהּ", "מִתּוֹךְ", "הָאוֹכֶל", "בְּשֵׁילָה", "הִיא", "כָל", "צוֹרְכָהּ."]) ∧
    (disputed a b c = true ↔ (a || b) = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 30).take 6 = ["רַבָּנָן", "דְּקֵיסָרִין", "אָמְרֵי", "וְיִהְיוּ", "יָפוֹת", "לָאֲכִילָה."]) ∧
    (disputed a b true ≠ disputed a b false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DatesEatingCriterion
