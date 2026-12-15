import VerifiedTalmud.Catalog
/-! 68a:11–13. Test attribution of the dispute to a clause of the mishna, keeping the later resolution outside the model. The subsequent pure examination leaves room for Levi’s doubt and challenges the proposed certainty. -/
namespace Talmud.TestingTheTwoClausesForRavAndLevi
open Catalog

def paragraph11 : List String := ["גמ׳", "איתמר", "רב", "אמר", "זבה", "ודאי", "ולוי", "אמר", "זבה", "ספק"]
def paragraph12 : List String := ["אהייא", "אילימא", "ארישא", "הרי", "זו", "בחזקת", "טהורה", "קתני"]
def paragraph13 : List String := ["אלא", "אסיפא", "בשלמא", "ספק", "זבה", "אמרינן", "אלא", "זבה", "ודאי", "נמי", "הרי", "בדקה", "ומצאה", "טהורה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
inductive Verdict where | definite | doubtful deriving DecidableEq
abbrev fitsClause (later : Bool) (v : Verdict) := later && v == .doubtful

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 2 = ["רב", "אמר"]) else
  if p = «levi-b-sisi» then decide ((words.drop 6).take 2 = ["ולוי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 2).take 8 = ["רב", "אמר", "זבה", "ודאי", "ולוי", "אמר", "זבה", "ספק"] ∧
     (words.drop 11).take 7 = ["אילימא", "ארישא", "הרי", "זו", "בחזקת", "טהורה", "קתני"]) ∧
    (fitsClause false .definite = false ∧ fitsClause false .doubtful = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Verdict) :
    (inPassage «rav» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 18).take 6 = ["אלא", "אסיפא", "בשלמא", "ספק", "זבה", "אמרינן"] ∧
     (words.drop 28).take 4 = ["הרי", "בדקה", "ומצאה", "טהורה"]) ∧
    (fitsClause true v = true ↔ v = .doubtful) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TestingTheTwoClausesForRavAndLevi
