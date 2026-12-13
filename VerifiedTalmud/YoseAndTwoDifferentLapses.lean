import VerifiedTalmud.Catalog
/-! 2:1:12. Rabbi Yose asks whether the lapses combine. Count in half-olive units. At a threshold of two, the reported quantities reach it exactly under aggregation. The question is left open. Among nonnegative integral counts of half-units, the two methods straddle the full threshold exactly when each part is one half-unit. -/
namespace Talmud.YoseAndTwoDifferentLapses
open Catalog

def words : List String := ["רִבִּי", "יָסַי", "בָעֵי.", "אָכַל", "חֲצִי", "זַיִת", "בִּידִיעַת", "קוֹדֶשׁ", "וְהֶעֱלֵם", "טוּמְאָה", "וְכַחֲצִי", "זַיִת", "בִּידִיעַת", "טוּמְאָה", "וְהֶעֱלֵם", "קוֹדֶשׁ", "הֶעֱלֵימוֹת", "מָהוּ", "שֶׁיִּצְטָרְפוּ."]

def combine (sameLapse : Bool) (a b : Nat) := if sameLapse then a+b else max a b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 2 = ["רִבִּי", "יָסַי"]) else
  false

theorem textualCase (together : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 4).take 6 = ["חֲצִי", "זַיִת", "בִּידִיעַת", "קוֹדֶשׁ", "וְהֶעֱלֵם", "טוּמְאָה"] ∧
     (words.drop 10).take 6 = ["וְכַחֲצִי", "זַיִת", "בִּידִיעַת", "טוּמְאָה", "וְהֶעֱלֵם", "קוֹדֶשׁ"] ∧
     (words.drop 16).take 3 = ["הֶעֱלֵימוֹת", "מָהוּ", "שֶׁיִּצְטָרְפוּ."]) ∧
    (2 ≤ combine together 1 1 ↔ together = true) := by
  refine ⟨by decide, ?_⟩
  cases together <;> decide

theorem consequence (x y : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 6).take 4 = ["בִּידִיעַת", "קוֹדֶשׁ", "וְהֶעֱלֵם", "טוּמְאָה"] ∧
     (words.drop 12).take 4 = ["בִּידִיעַת", "טוּמְאָה", "וְהֶעֱלֵם", "קוֹדֶשׁ"]) ∧
    ((2 ≤ combine true x y ∧ combine false x y < 2) ↔ x = 1 ∧ y = 1) := by
  refine ⟨by decide, ?_⟩
  simp [combine]; omega

end Talmud.YoseAndTwoDifferentLapses
