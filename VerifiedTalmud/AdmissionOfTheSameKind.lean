import VerifiedTalmud.Catalog
/-! 39b:11–12. On Rav’s reading, one verse requires admission of part of the claim. The first flag marks a partial admission, the second that it is of the kind claimed. Shmuel’s reading of the same phrases is not modeled. The other term requires that the admission be of the same kind as the claim, so admitting a different kind imposes no oath. -/
namespace Talmud.AdmissionOfTheSameKind
open Catalog

def paragraph11 : List String := ["ורב", "ההוא", "מיבעי", "ליה", "להודאה", "במקצת", "הטענה", "ושמואל", "כתיב", "הוא", "וכתיב", "זה", "דאי", "כפר", "במקצת", "ואודי", "במקצת", "חייב"]
def paragraph12 : List String := ["ורב", "חד", "להודאה", "במקצת", "הטענה", "וחד", "להודאה", "ממין", "הטענה", "ושמואל", "לאו", "ממילא", "שמעת", "מיניה", "דחסרה", "לה", "טענה"]

def words : List String := paragraph11 ++ paragraph12
abbrev oathOwed (admitsPart sameKind : Bool) := admitsPart && sameKind

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["ושמואל"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 3 = ["להודאה", "במקצת", "הטענה"]) ∧
    (oathOwed true true = true ∧ oathOwed false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 4 = ["וחד", "להודאה", "ממין", "הטענה"]) ∧
    (oathOwed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdmissionOfTheSameKind
