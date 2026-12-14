import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:13–14. The first flag says the item came into the finder’s hand, the second that the owner lost it. The question asks what the other phrase adds. Ravnai: “and you have found it” means it came into his hand; only then, and only for a lost item, does the duty arise. -/
namespace Talmud.AndYouFoundItMeansInHand
open Catalog

def paragraph13 : List String := ["ולמאן", "דנפקא", "ליה", "מאשר", "תאבד", "האי", "ומצאתה", "מאי", "עביד", "ליה"]
def paragraph14 : List String := ["ההוא", "מיבעי", "ליה", "לכדרבנאי", "דאמר", "רבנאי", "ומצאתה", "דאתאי", "לידיה", "משמע"]

def words : List String := paragraph13 ++ paragraph14
abbrev mustReturn (cameToHand lostByOwner : Bool) : Bool := cameToHand && lostByOwner

def inPassage (p : Person) : Bool :=
  if p = «ravnai» then decide ((words.drop 15).take 1 = ["רבנאי"]) else
  false

theorem textualCase  :
    (inPassage «ravnai» = true ∧
     (words.drop 0).take 10 = ["ולמאן", "דנפקא", "ליה", "מאשר", "תאבד", "האי", "ומצאתה", "מאי", "עביד", "ליה"]) ∧
    (mustReturn true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «ravnai» = true ∧
     (words.drop 16).take 4 = ["ומצאתה", "דאתאי", "לידיה", "משמע"]) ∧
    (mustReturn a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AndYouFoundItMeansInHand
