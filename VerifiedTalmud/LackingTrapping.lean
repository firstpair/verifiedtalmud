import VerifiedTalmud.Catalog
/-! 24a:1–2. The flag records that the creature still needs to be trapped. Count one for beasts and one for birds. -/
namespace Talmud.LackingTrapping
open Catalog

def paragraph1 : List String := ["המחוסר", "צידה", "אסור", "ושאינו", "מחוסר", "צידה", "מותר:"]
def paragraph2 : List String := ["גמ׳", "ורמינהו", "ביברין", "של", "חיה", "ושל", "עופות", "אין", "צדין", "מהם", "ביום", "טוב", "ואין", "נותנין", "לפניהם", "מזונות", "קשיא", "חיה", "אחיה", "קשיא", "עופות", "אעופות"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (lacksTrapping : Bool) := !lacksTrapping

theorem textualCase (l : Bool) :
    ((words.drop 0).take 7 = ["המחוסר", "צידה", "אסור", "ושאינו", "מחוסר", "צידה", "מותר:"]) ∧
    (permitted l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b f : Nat) :
    ((words.drop 23).take 6 = ["קשיא", "חיה", "אחיה", "קשיא", "עופות", "אעופות"]) ∧
    (b = 1 → f = 1 → b + f = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LackingTrapping
