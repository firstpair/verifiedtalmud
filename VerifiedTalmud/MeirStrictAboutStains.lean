import VerifiedTalmud.Catalog
/-! 5a:8. The first flag marks Rabbi Meir’s view, the second a woman with a regular period (the baraita’s first case). Rabbi Meir makes the stain impure retroactively even for women whose time suffices for their sightings. ר"מ is taken as rabbi-meir by the project’s reading of the abbreviation. Rabbi Meir (strictness 1) holds every woman’s stain impure retroactively. -/
namespace Talmud.MeirStrictAboutStains
open Catalog

def words : List String := ["מכלל", "דתנא", "קמא", "סבר", "אפי'", "למפרע", "אין", "ר\"מ", "היא", "דמחמיר", "גבי", "כתמים", "דתניא", "כל", "הנשים", "כתמן", "טמא", "למפרע", "ונשים", "שאמרו", "חכמים", "דיין", "שעתן", "כתמן", "טמא", "למפרע", "דר\"מ"]

abbrev retroactive (meirView hasRegularPeriod : Bool) : Bool := meirView || hasRegularPeriod
abbrev strictness (p : Person) : Nat := if p = «rabbi-meir» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 3 = ["ר\"מ", "היא", "דמחמיר"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 8 = ["ונשים", "שאמרו", "חכמים", "דיין", "שעתן", "כתמן", "טמא", "למפרע"]) ∧
    (retroactive m r = true ↔ (m = true ∨ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 5 = ["כל", "הנשים", "כתמן", "טמא", "למפרע"]) ∧
    (strictness «rabbi-meir» = 1 ∧ retroactive true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirStrictAboutStains
