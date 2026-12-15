import VerifiedTalmud.Catalog
/-! 16b:18–19. He reads “one reason and another”: it is not placing hands at all, and it was done to please the women. One each makes two. The flags mark that the sides were permitted for leaning and that the women were told to lean on the sides. Had the sides been permitted, the women would have been told to use them; since they were not, the sides are forbidden. -/
namespace Talmud.AmiOnWomenEasingTheirHands
open Catalog

def paragraph18 : List String := ["א\"ר", "אמי", "חדא", "ועוד", "קאמר", "חדא", "דליתא", "לסמיכה", "כלל", "ועוד", "כדי", "לעשות", "נחת", "רוח", "לנשים"]
def paragraph19 : List String := ["אמר", "רב", "פפא", "שמע", "מינה", "צדדין", "אסורין", "דאי", "ס\"ד", "צדדין", "מותרין", "לסמוך", "לצדדין", "אלא", "לאו", "שמע", "מינה", "צדדין", "אסורין"]

def words : List String := paragraph18 ++ paragraph19
abbrev reasonsGiven (notPlacing pleaseWomen : Nat) : Nat := notPlacing + pleaseWomen
abbrev sidesForbidden (couldUseSides toldToUseSides : Bool) : Bool := !(couldUseSides && !toldToUseSides)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 1 = ["אמי"]) else
  if p = «rav-pappa» then decide ((words.drop 17).take 1 = ["פפא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 3 = ["חדא", "ועוד", "קאמר"]) ∧
    (a = 1 → b = 1 → reasonsGiven a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold reasonsGiven
  omega

theorem consequence (c t : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 4 = ["שמע", "מינה", "צדדין", "אסורין"]) ∧
    (sidesForbidden c t = false ↔ c = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.AmiOnWomenEasingTheirHands
