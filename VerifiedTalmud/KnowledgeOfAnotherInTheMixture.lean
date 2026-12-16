import VerifiedTalmud.Catalog
/-! 2:1:20. The person’s own knowledge is taken as sufficient. The first parameter represents the open question about another observer. They differ exactly when only the other person knows. The proof isolates the dilemma without resolving it. -/
namespace Talmud.KnowledgeOfAnotherInTheMixture
open Catalog

def words : List String := ["פְּשִׁיטָא", "שֶׁיְּדִיעָתוֹ", "מַתִּרָתוֹ.", "יְדִיעַת", "חֲבֵירוֹ", "מָהוּ", "שֶׁתַּתִּירוֹ.", "הֵיךְ", "עֲבִידָא.", "הוּא", "לֹא", "יָדַע", "בָּהּ.", "חֲבֵירוֹ", "יָדַע", "בָּהּ."]

abbrev permits508 (acceptOther own other : Bool) := own || (acceptOther && other)

theorem textualCase (a o : Bool) :
    ((words.drop 0).take 3 = ["פְּשִׁיטָא", "שֶׁיְּדִיעָתוֹ", "מַתִּרָתוֹ."]) ∧
    (permits508 a true o = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem consequence (x y : Bool) :
    ((words.drop 3).take 4 = ["יְדִיעַת", "חֲבֵירוֹ", "מָהוּ", "שֶׁתַּתִּירוֹ."] ∧
     (words.drop 9).take 7 = ["הוּא", "לֹא", "יָדַע", "בָּהּ.", "חֲבֵירוֹ", "יָדַע", "בָּהּ."]) ∧
    (permits508 true x y ≠ permits508 false x y ↔ x = false ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.KnowledgeOfAnotherInTheMixture
