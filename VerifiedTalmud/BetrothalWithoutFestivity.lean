import VerifiedTalmud.Catalog
/-! 18b:11. Consider only the festival restriction in this teaching. Separate the feast from the legal betrothal and include levirate marriage among the joyous occasions. -/
namespace Talmud.BetrothalWithoutFestivity
open Catalog

def words : List String := ["תא", "שמע", "דתנא", "דבי", "שמואל", "מארסין", "אבל", "לא", "כונסין", "ואין", "עושין", "סעודת", "אירוסין", "ולא", "מיבמין", "מפני", "ששמחה", "היא", "לו", "ש\"מ"]

inductive Event where | betrothal | marriage | feast | levirate deriving DecidableEq
abbrev allowed (e : Event) := e = .betrothal

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 3 = ["דתנא", "דבי", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["מארסין", "אבל", "לא", "כונסין"]) ∧
    (allowed .betrothal ∧ ¬ allowed .marriage) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Event) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 10 = ["ואין", "עושין", "סעודת", "אירוסין", "ולא", "מיבמין", "מפני", "ששמחה", "היא", "לו"]) ∧
    (¬ allowed e ↔ (e = .marriage ∨ e = .feast ∨ e = .levirate)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BetrothalWithoutFestivity
