import VerifiedTalmud.Catalog
/-! 2:6:2. Keep the pointed spelling and terminal punctuation. The aligned English gives yellow dye for the answer. The preceding mishna renders the headword saffron. Test the direction of the actual question and gloss only. No botanical synonym or reverse entry is inferred. -/
namespace Talmud.TheYellowDyeGloss
open Catalog

def words : List String := ["הלכה:", "מַהוּ", "חֲרִיעַ", "מוֹרִיקָא."]

abbrev term1093 := (words.drop 2).take 1
abbrev gloss1093 := words.drop 3
def explain1093 (entry : List String) : Option (List String) := if entry = term1093 then some gloss1093 else none

theorem textualCase  :
    ((words.drop 1).take 3 = ["מַהוּ", "חֲרִיעַ", "מוֹרִיקָא."]) ∧
    (explain1093 term1093 = some gloss1093 ∧ term1093.length = 1 ∧ gloss1093.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["חֲרִיעַ", "מוֹרִיקָא."]) ∧
    (explain1093 gloss1093 = none ∧ term1093 ++ gloss1093 = words.drop 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheYellowDyeGloss
