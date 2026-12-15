import VerifiedTalmud.Catalog
/-! 56a:1. It is only a kiss and he is exempt. The first flag says the insertion is less than the corona, the second that the contact is external only. With Shmuel, who makes one liable for external contact. The first flag says the contact is external, the second that Shmuel’s view is followed. -/
namespace Talmud.KissOnlyAgainstShmuel
open Catalog

def words : List String := ["מכאן", "ואילך", "אינו", "אלא", "נשיקה", "ופטור", "עליה", "ופליג", "אדשמואל:"]

abbrev exempt (lessThanCorona externalOnly : Bool) : Bool := lessThanCorona && externalOnly
abbrev liableShmuel (externalContact shmuelView : Bool) : Bool := externalContact && shmuelView

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 2 = ["ופליג", "אדשמואל:"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 7 = ["מכאן", "ואילך", "אינו", "אלא", "נשיקה", "ופטור", "עליה"]) ∧
    (exempt true true = true ∧ exempt l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 7).take 2 = ["ופליג", "אדשמואל:"]) ∧
    (liableShmuel true true = true ∧ liableShmuel e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.KissOnlyAgainstShmuel
