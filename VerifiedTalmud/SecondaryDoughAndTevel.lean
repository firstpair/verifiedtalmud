import VerifiedTalmud.Catalog
/-! 2:3:8. Read the opening qualification as the hallah case contrasted with tevel. Hold the degree of impurity fixed and consider only invalidation by this contact. Compare a rule based on contact alone with the distinction between hallah and still untithed dough. -/
namespace Talmud.SecondaryDoughAndTevel
open Catalog

def words : List String := ["וְעִיסָּתָהּ", "חַלָּה.", "אֲבָל", "בְּעִיסָּה", "שְׁנִיָיה", "אֵין", "לַשֵּׁינִי", "מַגַּע", "אֶצֶל", "הַטֵּבֵל."]

abbrev invalid1779 (isHallah touched : Bool) := isHallah && touched

theorem textualCase (t : Bool) :
    ((words.drop 0).take 10 = ["וְעִיסָּתָהּ", "חַלָּה.", "אֲבָל", "בְּעִיסָּה", "שְׁנִיָיה", "אֵין", "לַשֵּׁינִי", "מַגַּע", "אֶצֶל", "הַטֵּבֵל."]) ∧
    (invalid1779 true t ≠ invalid1779 false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h t : Bool) :
    ((words.drop 5).take 5 = ["אֵין", "לַשֵּׁינִי", "מַגַּע", "אֶצֶל", "הַטֵּבֵל."]) ∧
    (t ≠ invalid1779 h t ↔ h = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.SecondaryDoughAndTevel
