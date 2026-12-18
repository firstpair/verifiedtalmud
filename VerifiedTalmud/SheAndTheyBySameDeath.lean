import VerifiedTalmud.Catalog
/-! 11:6:5. The same death as she. Same. -/
namespace Talmud.SheAndTheyBySameDeath
open Catalog

def words : List String := ["כְּיוֹצֵא", "בָהֶם", "בִּשְׂרֵיפָה", "הִיא", "וָהֵן", "בִּשְׂרֵיפָה.", "כְּיוֹצֵא", "בָהֶן", "בִּסְקִילָה", "הִיא", "וָהֵן", "בִּסְקִילָה.", "כְּיוֹצֵא", "בָהֶן", "בְּחֶנֶק", "הִיא", "וָהֵן", "בְּחֶנֶק."]

abbrev same3143 (d : String) : String := d

theorem textualCase  :
    ((words.drop 0).take 6 = ["כְּיוֹצֵא", "בָהֶם", "בִּשְׂרֵיפָה", "הִיא", "וָהֵן", "בִּשְׂרֵיפָה."]) ∧
    (same3143 "burning" = "burning") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["כְּיוֹצֵא", "בָהֶן", "בְּחֶנֶק", "הִיא", "וָהֵן", "בְּחֶנֶק."]) ∧
    (same3143 "strangulation" = "strangulation") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SheAndTheyBySameDeath
