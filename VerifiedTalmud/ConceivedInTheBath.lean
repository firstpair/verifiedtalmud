import VerifiedTalmud.Catalog
/-! 15a:1–2. The first flag marks that one with Shmuel’s ability is rare and the second the concern that she conceived in a bath. Given both, she remains a virgin for the High Priest. The first flag marks semen shot like an arrow at the moment of conception and the second at its release. Shmuel’s rule holds if it was shot like an arrow initially. -/
namespace Talmud.ConceivedInTheBath
open Catalog

def paragraph1 : List String := ["יכול", "אני", "לבעול", "כמה", "בעילות", "בלא", "דם", "או", "דלמא", "דשמואל", "לא", "שכיחא", "אמר", "להו", "דשמואל", "לא", "שכיח", "וחיישינן", "שמא", "באמבטי", "עיברה"]
def paragraph2 : List String := ["והאמר", "שמואל", "כל", "שכבת", "זרע", "שאינו", "יורה", "כחץ", "אינו", "מזרעת", "מעיקרא", "נמי", "יורה", "כחץ", "הוה"]

def words : List String := paragraph1 ++ paragraph2
abbrev fertilizes (arrowAtRelease arrowInitially : Bool) := arrowAtRelease || arrowInitially
abbrev presumedVirgin (shmuelRare bathConcern : Bool) := shmuelRare && bathConcern

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["דשמואל"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 4 = ["וחיישינן", "שמא", "באמבטי", "עיברה"]) ∧
    (presumedVirgin true true = true ∧ presumedVirgin false b = false ∧ presumedVirgin s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 31).take 5 = ["מעיקרא", "נמי", "יורה", "כחץ", "הוה"]) ∧
    (fertilizes false true = true ∧ fertilizes false false = false ∧ fertilizes true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ConceivedInTheBath
