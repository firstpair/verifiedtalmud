import VerifiedTalmud.Catalog
/-! 27b:2–4. View 1 is Rava’s argument that he could have claimed the other road; view 2 is Abaye’s, that no such argument stands where witnesses can testify. The flag marks a matter witnesses could confirm. In her case there is only a suspicion, no available witnesses, so the argument holds under either view. -/
namespace Talmud.MigoWhereWitnessesCanBeFound
open Catalog

def paragraph2 : List String := ["ומאי", "שנא", "מההוא", "מעשה", "דההוא", "גברא", "דאגר", "ליה", "חמרא", "לחבריה", "א\"ל", "לא", "תיזיל", "באורחא", "דנהר", "פקוד", "דאיכא", "מיא", "זיל", "באורחא", "דנרש", "דליכא", "מיא", "ואזל", "איהו", "באורחא", "דנהר", "פקוד", "ומית", "חמרא"]
def paragraph3 : List String := ["אתא", "לקמיה", "דרבא", "א\"ל", "אין", "באורחא", "דנהר", "פקוד", "אזלי", "מיהו", "לא", "הוו", "מיא", "אמר", "רבא", "מה", "לי", "לשקר", "אי", "בעי", "א\"ל", "באורחא", "דנרש", "אזלי", "ואמר", "ליה", "אביי", "מה", "לי", "לשקר", "במקום", "עדים", "לא", "אמרינן"]
def paragraph4 : List String := ["הכי", "השתא", "התם", "ודאי", "איכא", "עדים", "דאיכא", "מיא", "הכא", "ודאי", "איטמי", "חששא", "הוא", "ובמקום", "חששא", "אמרינן:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev believed (view : Nat) (witnessesAvailable : Bool) := decide (view = 1) || !witnessesAvailable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 1 = ["דרבא"]) else
  if p = «abaye» then decide ((words.drop 56).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 43).take 7 = ["אמר", "רבא", "מה", "לי", "לשקר", "אי", "בעי"]) ∧
    (believed 1 true = true ∧ believed 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 72).take 7 = ["הכא", "ודאי", "איטמי", "חששא", "הוא", "ובמקום", "חששא"]) ∧
    (believed v false = true) := by
  refine ⟨by decide, ?_⟩
  simp [believed]

end Talmud.MigoWhereWitnessesCanBeFound
