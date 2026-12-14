import VerifiedTalmud.Catalog
/-! 43a:19. The Gemara names Rabbi Eliezer by an abbreviation; he is not linked to a catalog entry. Flags: full leaven; only hardened leaven. He does not put hardened leaven by itself under the prohibition. -/
namespace Talmud.LeavenMixtureUnderAProhibition
open Catalog

def words : List String := ["מאן", "שמעת", "ליה", "דאמר", "על", "עירובו", "בלאו", "ר\"א", "היא", "ואילו", "נוקשה", "בעיניה", "לא", "קאמר", "ש\"מ", "נוקשה", "לר\"א", "לית", "ליה"]

abbrev underLav (fullLeaven hardenedOnly : Bool) := fullLeaven && !hardenedOnly

theorem textualCase (h : Bool) :
    ((words.drop 0).take 7 = ["מאן", "שמעת", "ליה", "דאמר", "על", "עירובו", "בלאו"]) ∧
    (underLav true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    ((words.drop 9).take 5 = ["ואילו", "נוקשה", "בעיניה", "לא", "קאמר"]) ∧
    (underLav f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LeavenMixtureUnderAProhibition
