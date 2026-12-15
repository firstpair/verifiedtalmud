import VerifiedTalmud.Catalog
/-! 45a:10–11. The first flag marks the enactment, the second that the defenders carry their weapons. They return to their places armed. Where Israel won, the two thousand cubits stand; where Israel was defeated, the soldiers may go back beyond them. -/
namespace Talmud.DefeatedSoldiersReturnArmed
open Catalog

def paragraph10 : List String := ["פעם", "אחת", "הכירו", "בהן", "אויבים", "ורדפו", "אחריהם", "ונכנסו", "ליטול", "כלי", "זיינן", "ונכנסו", "אויבים", "אחריהן", "דחקו", "זה", "את", "זה", "והרגו", "זה", "את", "זה", "יותר", "ממה", "שהרגו", "אויבים", "באותה", "שעה", "התקינו", "שיהו", "חוזרין", "למקומן", "בכלי", "זיינן"]
def paragraph11 : List String := ["רב", "נחמן", "בר", "יצחק", "אמר", "ל\"ק", "כאן", "שנצחו", "ישראל", "את", "אומות", "העולם", "כאן", "שנצחו", "אומות", "העולם", "את", "עצמן"]

def words : List String := paragraph10 ++ paragraph11
abbrev returnHome (enacted withWeapons : Bool) : Bool := enacted && withWeapons
abbrev beyondLimitAllowed (israelWon : Bool) : Bool := !israelWon

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 34).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 28).take 6 = ["התקינו", "שיהו", "חוזרין", "למקומן", "בכלי", "זיינן"]) ∧
    (returnHome true true = true ∧ returnHome e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 40).take 12 = ["כאן", "שנצחו", "ישראל", "את", "אומות", "העולם", "כאן", "שנצחו", "אומות", "העולם", "את", "עצמן"]) ∧
    (beyondLimitAllowed true = false ∧ beyondLimitAllowed false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DefeatedSoldiersReturnArmed
