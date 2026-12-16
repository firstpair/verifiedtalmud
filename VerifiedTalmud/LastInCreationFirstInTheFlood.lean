import VerifiedTalmud.Catalog
/-! 18a:18–19. The serpent precedes Eve and Eve precedes Adam. These ranks refer to the order in the narrative. The Flood verse lists people before animals. This sequence is independent of the order of the curses. -/
namespace Talmud.LastInCreationFirstInTheFlood
open Catalog

def paragraph18 : List String := ["בשלמא", "אחור", "למעשה", "בראשית", "דלא", "איברי", "עד", "מעלי", "שבתא", "אלא", "וקדם", "לפורענות", "מאי", "היא", "אילימא", "משום", "קללה", "הא", "בתחילה", "נתקלל", "נחש", "ולבסוף", "נתקללה", "חוה", "ולבסוף", "נתקלל", "אדם"]
def paragraph19 : List String := ["אלא", "למבול", "דכתיב", "(בראשית", "ז,", "כג)", "וימח", "את", "כל", "היקום", "אשר", "על", "פני", "האדמה", "מאדם", "ועד", "בהמה", "וגו'"]

def words : List String := paragraph18 ++ paragraph19
abbrev curses324 (snake eve adam : Nat) := snake < eve ∧ eve < adam
abbrev flood324 (human animal : Nat) := human < animal

def inPassage (p : Person) : Bool :=
  if p = «eve» then decide ((words.drop 23).take 1 = ["חוה"]) else
  if p = «adam» then decide ((words.drop 26).take 1 = ["אדם"]) else
  false

theorem textualCase (s e a : Nat) :
    (inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 17).take 10 = ["הא", "בתחילה", "נתקלל", "נחש", "ולבסוף", "נתקללה", "חוה", "ולבסוף", "נתקלל", "אדם"]) ∧
    (curses324 s e a → ¬ a < s) := by
  refine ⟨by decide, ?_⟩
  unfold curses324
  omega

theorem consequence (h b : Nat) :
    (inPassage «eve» = true ∧
     inPassage «adam» = true ∧
     (words.drop 27).take 2 = ["אלא", "למבול"] ∧
     (words.drop 41).take 3 = ["מאדם", "ועד", "בהמה"]) ∧
    (flood324 h b → ¬ b ≤ h) := by
  refine ⟨by decide, ?_⟩
  unfold flood324
  omega

end Talmud.LastInCreationFirstInTheFlood
