import VerifiedTalmud.Catalog
/-! 4:10:2. Liable. Liable. -/
namespace Talmud.IBindYou
open Catalog

def words : List String := ["הלכה:", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "כול׳", "עַד", "סוֹפָהּ.", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "סְתָם.", "חַיָיבִין.", "אוֹסֶרְכֶם", "אָנִי", "כּוֹבֶלְכֶם", "אָנִי.", "חַיָיבִין."]

abbrev liable4259 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 5 = ["מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "סְתָם.", "חַיָיבִין."]) ∧
    (liable4259 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["אוֹסֶרְכֶם", "אָנִי", "כּוֹבֶלְכֶם", "אָנִי.", "חַיָיבִין."]) ∧
    (liable4259 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IBindYou
