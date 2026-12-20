import VerifiedTalmud.Catalog
/-! 15a:25. Order the entries as mourner, ostracized person and leper. Bar Kappara’s image supports the first entry. Allow arbitrary values for the remaining questions. Model the unresolved inquiry in the continuation as two unspecified truth values. The four assignments yield different triples, with no claim that all were advocated. -/
namespace Talmud.OneBedRuleAndTwoOpenQuestions
open Catalog

def words : List String := ["אבל", "חייב", "בכפיית", "המטה", "דתני", "בר", "קפרא"]
def context15bp1 : List String := ["דמות", "דיוקני", "נתתי", "בהן", "ובעונותיהם", "הפכתיה", "כפו", "מטותיהן", "עליה", "מנודה", "ומצורע", "מה", "הן", "בכפיית", "המטה", "תיקו"]


def ruling (excluded leper : Bool) := (true, excluded, leper)

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 4).take 3 = ["דתני", "בר", "קפרא"]) else
  false

theorem obligation (x y : Bool) :
    (inPassage «bar-kappara» = true ∧
     (context15bp1.drop 6).take 3 = ["כפו", "מטותיהן", "עליה"] ∧
     (words.drop 0).take 4 = ["אבל", "חייב", "בכפיית", "המטה"]) ∧
    ((ruling x y).1 = true ∧ (ruling x y).1 = (ruling (!x) (!y)).1) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem independence (a b c d : Bool) :
    (inPassage «bar-kappara» = true ∧
     (context15bp1.drop 9).take 7 = ["מנודה", "ומצורע", "מה", "הן", "בכפיית", "המטה", "תיקו"] ∧
     (words.drop 0).take 7 = ["אבל", "חייב", "בכפיית", "המטה", "דתני", "בר", "קפרא"]) ∧
    (ruling a b = ruling c d ↔ a = c ∧ b = d) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.OneBedRuleAndTwoOpenQuestions
