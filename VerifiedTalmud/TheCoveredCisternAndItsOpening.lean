import VerifiedTalmud.Catalog
/-! 8:3:8. For a nearby cistern in the ordinary comparison, high means reaching the threshold in the mishna. A solid cover assigns use to the lower residents regardless of height. The aligned text leaves the name after Rebbi incomplete. Record use through an opening as a separate mode without inferring exclusive ownership. -/
namespace Talmud.TheCoveredCisternAndItsOpening
open Catalog

def words : List String := ["בְּשֶׁאֵין", "שָׁם", "תִּקְרָה.", "אֲבָל", "יֵשׁ", "שָׁם", "תִּקְרָה", "אֲפִילוּ", "גָבוֹהַּ", "כַּמָּה", "שֶׁלְּתַחְתּוֹנִים", "הִיא.", "אָמַר", "רִבִּי.", "בְּשֶׁאֵין", "שָׁם", "נֶקֶב.", "אֲבָל", "אִם", "יֵשׁ", "שָׁם", "נֶקֵב", "מִשְׁתַּמֵּשׁ", "דֶּרֶךְ", "הַנֶּקֶב."]

inductive Use1051 where
  | lower | balcony | throughHole
  deriving DecidableEq
open Use1051
def use1051 (covered hole high : Bool) := if covered then (if hole then throughHole else lower) else if high then balcony else lower

theorem textualCase (c : Bool) :
    ((words.drop 0).take 12 = ["בְּשֶׁאֵין", "שָׁם", "תִּקְרָה.", "אֲבָל", "יֵשׁ", "שָׁם", "תִּקְרָה", "אֲפִילוּ", "גָבוֹהַּ", "כַּמָּה", "שֶׁלְּתַחְתּוֹנִים", "הִיא."]) ∧
    (use1051 c false true ≠ use1051 c false false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c h tall : Bool) :
    ((words.drop 12).take 5 = ["אָמַר", "רִבִּי.", "בְּשֶׁאֵין", "שָׁם", "נֶקֶב."] ∧
     (words.drop 17).take 8 = ["אֲבָל", "אִם", "יֵשׁ", "שָׁם", "נֶקֵב", "מִשְׁתַּמֵּשׁ", "דֶּרֶךְ", "הַנֶּקֶב."]) ∧
    (use1051 c h tall = throughHole ↔ c = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> cases tall <;> decide

end Talmud.TheCoveredCisternAndItsOpening
