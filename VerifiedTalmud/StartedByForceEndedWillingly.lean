import VerifiedTalmud.Catalog
/-! 51b:11–12. The first flag selects Rava’s view, the second records witnesses that she cried out from beginning to end. Rava permits wherever it began by force, even if it ended willingly. -/
namespace Talmud.StartedByForceEndedWillingly
open Catalog

def paragraph11 : List String := ["ולאבוה", "דשמואל", "אונס", "דשריא", "רחמנא", "היכי", "משכחת", "לה", "כגון", "דקאמרי", "עדים", "שצווחה", "מתחלה", "ועד", "סוף"]
def paragraph12 : List String := ["ופליגא", "דרבא", "דאמר", "רבא", "כל", "שתחלתה", "באונס", "וסוף", "ברצון", "אפי'", "היא", "אומרת", "הניחו", "לו", "שאלמלא", "(לא)", "נזקק", "לה", "היא", "שוכרתו", "מותרת", "מ\"ט", "יצר", "אלבשה"]

def words : List String := paragraph11 ++ paragraph12
abbrev permittedToHusband (rava screamedThroughout : Bool) := rava || screamedThroughout

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 0).take 2 = ["ולאבוה", "דשמואל"]) else
  if p = «rava» then decide ((words.drop 17).take 3 = ["דאמר", "רבא", "כל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["כגון", "דקאמרי", "עדים", "שצווחה", "מתחלה", "ועד", "סוף"]) ∧
    (permittedToHusband false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s v : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["כל", "שתחלתה", "באונס", "וסוף", "ברצון"]) ∧
    (permittedToHusband true s = true ∧ (permittedToHusband v false = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.StartedByForceEndedWillingly
