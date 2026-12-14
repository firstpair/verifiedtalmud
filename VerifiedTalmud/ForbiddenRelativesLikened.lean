import VerifiedTalmud.Catalog
/-! 67b:15–16. The source cases are never released while the one who causes the prohibition lives. A married woman can be released in her husband’s lifetime. The verse joins all the forbidden relations, so each is likened to a wife’s sister, with whom betrothal does not take effect. -/
namespace Talmud.ForbiddenRelativesLikened
open Catalog

def paragraph15 : List String := ["אשת", "איש", "נמי", "איכא", "למיפרך", "מה", "להנך", "שכן", "אין", "לה", "היתר", "בחיי", "אוסרן", "תאמר", "באשת", "איש", "שיש", "לה", "היתר", "בחיי", "אוסרן"]
def paragraph16 : List String := ["אלא", "א\"ר", "יונה", "ואיתימא", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "קרא", "(ויקרא", "יח,", "כט)", "כל", "אשר", "יעשה", "מכל", "התועבות", "האלה", "ונכרתו", "הוקשו", "כל", "העריות", "כולם", "לאחות", "אשה", "מה", "אחות", "אשה", "לא", "תפסי", "בה", "קידושין", "אף", "כל", "עריות", "כולם", "לא", "תפסי", "בה", "קידושין"]

def words : List String := paragraph15 ++ paragraph16
abbrev analogyStands (sourceNeverReleased targetReleasable : Bool) := !(sourceNeverReleased && targetReleasable)
abbrev betrothalTakes (forbiddenRelative likenedToWifesSister : Bool) := !(forbiddenRelative && likenedToWifesSister)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 23).take 2 = ["יונה", "ואיתימא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 25).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 7).take 6 = ["שכן", "אין", "לה", "היתר", "בחיי", "אוסרן"]) ∧
    (analogyStands true t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 42).take 6 = ["הוקשו", "כל", "העריות", "כולם", "לאחות", "אשה"]) ∧
    (betrothalTakes true l = false ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ForbiddenRelativesLikened
