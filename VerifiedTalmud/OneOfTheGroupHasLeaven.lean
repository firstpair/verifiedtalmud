import VerifiedTalmud.Catalog
/-! 63b:10–11. The flags record leaven held by the slaughterer and by a member of the group. The verse says “leaven”, not “your leaven”. Only that of those who are subject to “shall not remain” for this offering, the members of the group. -/
namespace Talmud.OneOfTheGroupHasLeaven
open Catalog

def paragraph10 : List String := ["בעא", "מיניה", "רב", "אושעיא", "מרבי", "אמי", "אין", "לו", "לשוחט", "ויש", "לו", "לאחד", "מבני", "חבורה", "מהו", "אמר", "ליה", "מי", "כתיב", "לא", "תשחט", "על", "חמצך", "(שמות", "לד,", "כה)", "לא", "תשחט", "על", "חמץ", "כתיב"]
def paragraph11 : List String := ["אמר", "ליה", "אי", "הכי", "אפילו", "לאחד", "בסוף", "העולם", "נמי", "אמר", "ליה", "אמר", "קרא", "לא", "תשחט", "ולא", "ילין", "לא", "תשחט", "על", "חמץ", "הנך", "דקיימי", "עליה", "משום", "לא", "ילין"]

def words : List String := paragraph10 ++ paragraph11
abbrev violates (slaughtererHasLeaven memberHasLeaven : Bool) := slaughtererHasLeaven || memberHasLeaven
abbrev counted (hasLeaven partOfGroup : Bool) := hasLeaven && partOfGroup

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 2).take 3 = ["רב", "אושעיא", "מרבי"]) else
  if p = «rabbi-ammi» then decide ((words.drop 4).take 3 = ["מרבי", "אמי", "אין"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 17).take 6 = ["מי", "כתיב", "לא", "תשחט", "על", "חמצך"]) ∧
    (violates false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (h p : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 52).take 6 = ["הנך", "דקיימי", "עליה", "משום", "לא", "ילין"]) ∧
    (counted h p = true ↔ h = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.OneOfTheGroupHasLeaven
