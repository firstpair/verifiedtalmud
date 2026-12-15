import VerifiedTalmud.Catalog
/-! 6:4:6. Menahem transmits Jonathan’s equal-cut requirement. The short names do not settle the identities of both speakers. The predicate tests only this qualified case. Unequal cuts defeat the stated condition regardless of the shape. -/
namespace Talmud.AFlutePatternAndEqualCuts
open Catalog

def words : List String := ["הָיוּ", "עֲשׂוּיִין", "כְּמִין", "סִינְפוֹן.", "מְנַחֵם", "בְּשֵׁם", "רִבִי", "יוֹנָתָן", "וְהוּא", "שֶׁיְּהֵא", "חוֹתְכָן", "בְּשָׁוֶה."]

abbrev meets (flute equalCuts : Bool) := flute && equalCuts

theorem textualCase (e : Bool) :
    ((words.drop 0).take 4 = ["הָיוּ", "עֲשׂוּיִין", "כְּמִין", "סִינְפוֹן."] ∧
     (words.drop 8).take 4 = ["וְהוּא", "שֶׁיְּהֵא", "חוֹתְכָן", "בְּשָׁוֶה."]) ∧
    (meets true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    ((words.drop 8).take 4 = ["וְהוּא", "שֶׁיְּהֵא", "חוֹתְכָן", "בְּשָׁוֶה."]) ∧
    (meets f false = false ∧ meets true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AFlutePatternAndEqualCuts
