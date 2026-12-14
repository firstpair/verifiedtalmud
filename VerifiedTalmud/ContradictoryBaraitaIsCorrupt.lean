import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73a:13–15. Inference value true means “a valid bill of divorce”. The first clause yields “not valid” and the last “valid”, so the two clauses pull opposite ways. The flags mark contradicting clauses and the baraita being the version stated in the study hall. A self-contradicting baraita was not stated there and is corrupt, so one follows reasoning. Ravina is not linked because the name has two bearers. -/
namespace Talmud.ContradictoryBaraitaIsCorrupt
open Catalog

def paragraph13 : List String := ["אמר", "ליה", "רבא", "ואימא", "מרישא", "אינו", "גט"]
def paragraph14 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "ומשום", "דקשיא", "רישא", "אסיפא", "לא", "מותבינן", "תיובתא", "מינה"]
def paragraph15 : List String := ["אמר", "ליה", "אין", "כיון", "דקשיא", "רישא", "אסיפא", "לא", "איתמר", "בי", "מדרשא", "ומשבשתא", "היא", "זיל", "בתר", "סברא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev inferenceFromClause (firstClause : Bool) : Bool := !firstClause
abbrev baraitaUsable (clausesContradict studyHallVersion : Bool) := !clausesContradict && studyHallVersion

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רבא", "ואימא"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 8).take 3 = ["רב", "אחא", "מדפתי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 3).take 4 = ["ואימא", "מרישא", "אינו", "גט"]) ∧
    (inferenceFromClause true = false ∧ inferenceFromClause false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 23).take 8 = ["כיון", "דקשיא", "רישא", "אסיפא", "לא", "איתמר", "בי", "מדרשא"]) ∧
    (baraitaUsable true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ContradictoryBaraitaIsCorrupt
