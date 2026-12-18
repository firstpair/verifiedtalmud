import VerifiedTalmud.Catalog
import VerifiedTalmud.ReadingConvergence
/-! 50a:18. The question continues Zechariah 14:9 from 50a:16. Start with different written and spoken forms as in 50a:19. Under two conventions exactly one must change to produce agreement. Use the continuation’s distinction between reading and writing. This tests conventions alone. It makes no inference about a change in divine unity. -/
namespace Talmud.UnityAndTheTwoConventions
open Catalog

def words : List String := ["ושמו", "אחד", "מאי", "אחד", "אטו", "האידנא", "לאו", "שמו", "אחד", "הוא"]

abbrev agree1497 (written readAlike : Bool) := written == readAlike

def inPassage (p : Person) : Bool :=
  if p = «zechariah» then decide ((words.drop 0).take 2 = ["ושמו", "אחד"]) else
  false

theorem textualCase (u v : Bool) :
    (inPassage «zechariah» = true ∧
     (words.drop 0).take 4 = ["ושמו", "אחד", "מאי", "אחד"]) ∧
    (agree1497 (!u) v = true ↔ u ≠ v) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases v <;> decide

theorem consequence (c m : Prop) :
    (inPassage «zechariah» = true ∧
     (words.drop 4).take 6 = ["אטו", "האידנא", "לאו", "שמו", "אחד", "הוא"]) ∧
    (∀ p : Person, Talmud.ReadingConvergence.transition p True c m → (m ↔ c)) := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact h.2.trans (by simp)

end Talmud.UnityAndTheTwoConventions
