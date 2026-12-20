import VerifiedTalmud.Catalog
/-! 48b:1. Rav Pappa asks about improper intent while raking coals. Treat raking as a preliminary act and compare both possible classifications without deciding the dilemma. Hold the remaining ritual conditions fixed. The extension affects only preliminary acts that lack independent status as the service itself and carry the relevant intent. -/
namespace Talmud.RakingAndPreparation
open Catalog

def words : List String := ["חישב", "בחתיית", "גחלים", "מהו", "מכשירי", "מצוה", "כמצוה", "דמו", "או", "לא", "תיקו"]
def context48ap12 : List String := ["בעי", "רב", "פפא"]


def disqualified (direct preparatory extendRule intent : Bool) :=
  (direct || (preparatory && extendRule)) && intent

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context48ap12.drop 0).take 3 = ["בעי", "רב", "פפא"]) else
  false

theorem rakingAlone (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["חישב", "בחתיית", "גחלים", "מהו"]) ∧
    (disqualified false true true b ≠ disqualified false true false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem scopeOfTheDilemma (d p b : Bool) :
    ((words.drop 4).take 7 = ["מכשירי", "מצוה", "כמצוה", "דמו", "או", "לא", "תיקו"]) ∧
    (disqualified d p true b ≠ disqualified d p false b ↔ d = false ∧ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> cases b <;> decide

end Talmud.RakingAndPreparation
