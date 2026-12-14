import VerifiedTalmud.Catalog
/-! 73a:8–9. The flags record that the wave is struck with clubs and that the clubs are engraved with the divine names. Only then does it rest. Both numbers are in parasangs: three hundred between one wave and the next, and three hundred in height. -/
namespace Talmud.WavesThatSinkShips
open Catalog

def paragraph8 : List String := ["אמר", "רבה", "אשתעו", "לי", "נחותי", "ימא", "האי", "גלא", "דמטבע", "לספינה", "מיתחזי", "כי", "צוציתא", "דנורא", "חיוורתא", "ברישא", "ומחינן", "ליה", "באלוותא", "דחקיק", "עליה", "אהיה", "אשר", "אהיה", "יה", "ה'", "צבאות", "אמן", "אמן", "סלה", "ונייח"]
def paragraph9 : List String := ["אמר", "רבה", "אשתעו", "לי", "נחותי", "ימא", "בין", "גלא", "לגלא", "תלת", "מאה", "פרסי", "ורומא", "דגלא", "תלת", "מאה", "פרסי", "זימנא", "חדא", "הוה", "אזלינן", "באורחא", "ודלינן", "גלא", "עד", "דחזינן", "בי", "מרבעתיה", "דכוכבא", "זוטא", "והויא", "לי", "כמבזר", "ארבעין", "גריוי", "בזרא", "דחרדלא", "ואי", "דלינן", "טפי", "הוה", "מקלינן", "מהבליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev rests (struck engraved : Bool) := struck && engraved

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 4 = ["אמר", "רבה", "אשתעו", "לי"]) else
  false

theorem textualCase (s e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 16).take 3 = ["ומחינן", "ליה", "באלוותא"]) ∧
    (rests s e = true ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

theorem consequence (b h : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 37).take 11 = ["בין", "גלא", "לגלא", "תלת", "מאה", "פרסי", "ורומא", "דגלא", "תלת", "מאה", "פרסי"]) ∧
    (b = 300 → h = 300 → b + h = 600 ∧ b = h) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WavesThatSinkShips
