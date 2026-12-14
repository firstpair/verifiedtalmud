import VerifiedTalmud.Catalog
/-! 14a:8–9. The baraita reckons with a cubit of six handbreadths. Two tablets of six handbreadths take twelve; one handbreadth goes to the two walls, half to each. -/
namespace Talmud.ArkLengthAndTablets
open Catalog

def paragraph8 : List String := ["מיתיבי", "ארון", "שעשה", "משה", "אמתים", "וחצי", "ארכו", "ואמה", "וחצי", "רחבו", "ואמה", "וחצי", "קומתו", "באמה", "בת", "ששה", "טפחים"]
def paragraph9 : List String := ["והלוחות", "ארכן", "ששה", "ורחבן", "ששה", "ועביין", "שלשה", "מונחות", "כנגד", "ארכו", "של", "ארון", "כמה", "לוחות", "אוכלות", "בארון", "שנים", "עשר", "טפחים", "נשתיירו", "שם", "שלשה", "טפחים", "צא", "מהן", "טפח", "חציו", "לכותל", "זה", "וחציו", "לכותל", "זה", "נשתיירו", "שם", "שני", "טפחים", "שבהן", "ספר", "תורה", "מונח"]

def words : List String := paragraph8 ++ paragraph9
abbrev arkLength (cubit : Nat) : Nat := 2 * cubit + cubit / 2
abbrev roomForScroll (ark tablets walls : Nat) : Nat := ark - tablets - walls

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 4).take 3 = ["אמתים", "וחצי", "ארכו"]) ∧
    (arkLength 6 = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 49).take 8 = ["נשתיירו", "שם", "שני", "טפחים", "שבהן", "ספר", "תורה", "מונח"]) ∧
    (roomForScroll (arkLength 6) (6 + 6) 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArkLengthAndTablets
