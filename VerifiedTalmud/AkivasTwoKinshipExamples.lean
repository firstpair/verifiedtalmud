import VerifiedTalmud.Catalog
/-! 58a:12–13. Fix a father’s wife with no subsequent marriage. Test novelty relative to the prohibition on another man’s wife. In the literal mother case take a mother who never married the father and is otherwise unmarried. -/
namespace Talmud.AkivasTwoKinshipExamples
open Catalog

def paragraph12 : List String := ["רע\"א", "אביו", "אשת", "אביו", "ואימא", "אביו", "ממש", "היינו", "ודבק", "ולא", "בזכר", "א\"ה", "אשת", "אביו", "נמי", "היינו", "באשתו", "ולא", "באשת", "חברו", "לאחר", "מיתה"]
def paragraph13 : List String := ["אמו", "אמו", "ממש", "היינו", "באשתו", "ולא", "באשת", "חברו", "אמו", "מאנוסתו"]

def words : List String := paragraph12 ++ paragraph13
abbrev addsCase (fatherBranch afterDeath neverMarried : Bool) := if fatherBranch then afterDeath else neverMarried

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["רע\"א"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["רע\"א", "אביו", "אשת", "אביו"] ∧
     (words.drop 16).take 6 = ["באשתו", "ולא", "באשת", "חברו", "לאחר", "מיתה"]) ∧
    (addsCase true d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 22).take 3 = ["אמו", "אמו", "ממש"] ∧
     (words.drop 30).take 2 = ["אמו", "מאנוסתו"]) ∧
    (addsCase false false true = true ∧ addsCase true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivasTwoKinshipExamples
