import VerifiedTalmud.Catalog
/-! 14b:15–16. The flags mark that the priest is seated and that he moves slightly. The inference: one standing in a seated-like way is valid. Same flags. Perhaps “seated” means crouched on the heels, and “standing like seated” means moving slightly; a truly seated priest who does not move is invalid. -/
namespace Talmud.SeatedOrStandingPriest
open Catalog

def paragraph15 : List String := ["ת\"ש", "וכן", "יושב", "וכן", "שמאל", "פסול", "הא", "עומד", "דומיא", "דיושב", "כשר"]
def paragraph16 : List String := ["דלמא", "יושב", "דקשייף", "מישף", "עומד", "דומיא", "דיושב", "דנייד", "פורתא"]

def words : List String := paragraph15 ++ paragraph16
abbrev validService (seated movesSlightly : Bool) : Bool := !seated || movesSlightly

theorem textualCase (m : Bool) :
    ((words.drop 6).take 5 = ["הא", "עומד", "דומיא", "דיושב", "כשר"]) ∧
    (validService false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 15).take 5 = ["עומד", "דומיא", "דיושב", "דנייד", "פורתא"]) ∧
    (validService true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SeatedOrStandingPriest
