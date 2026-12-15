import VerifiedTalmud.Catalog
/-! 71a:20. Shmuel gives him a full seven days to heal after the fever leaves him; any count of days below seven does not yet permit the circumcision. The first flag marks that the seven days of healing are complete, the second that they ended on the eve of Passover; then he should have been circumcised that morning, before the time of the Paschal lamb. -/
namespace Talmud.SevenDaysAfterFever
open Catalog

def words : List String := ["וניתוב", "ליה", "כל", "שבעה", "(דאמר", "שמואל", "חלצתו", "חמה", "נותנין", "לו", "כל", "שבעה)", "דיהבינן", "ליה", "כל", "שבעה", "ונימהליה", "מצפרא", "בעינן"]

abbrev mayCircumcise (daysSinceFever : Nat) := decide (7 ≤ daysSinceFever)
abbrev shouldCircumciseMorning (healed onEve : Bool) := healed && onEve

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 3 = ["שמואל", "חלצתו", "חמה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["נותנין", "לו", "כל", "שבעה)"]) ∧
    (d < 7 → mayCircumcise d = false) := by
  refine ⟨by decide, ?_⟩
  intro h; unfold mayCircumcise; exact decide_eq_false (by omega)

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 2 = ["ונימהליה", "מצפרא"]) ∧
    (shouldCircumciseMorning true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SevenDaysAfterFever
