import VerifiedTalmud.Catalog
/-! 22a:5–6. Assume a minimum of three verses per reader in the five-verse example motivating Rav’s proposal to repeat a verse. Two readers can cover five verses only if the total count of verse readings exceeds the number of distinct verses. A disjoint division fails whatever the first reader takes. If a division or repeated reading supplies exactly one extra counted unit, two readers meeting the minimum must each have three. This arithmetic leaves the choice of procedure open. -/
namespace Talmud.ShmuelAndTheFiveCreationVerses
open Catalog

def paragraph5 : List String := ["רב", "אמר", "דולג", "מאי", "טעמא", "לא", "אמר", "פוסק", "קסבר", "כל", "פסוקא", "דלא", "פסקיה", "משה", "אנן", "לא", "פסקינן", "ליה"]
def paragraph6 : List String := ["ושמואל", "אמר", "פסקינן", "ליה", "והא", "אמר", "רבי", "חנניא", "קרא", "צער", "גדול", "היה", "לי", "אצל", "רבי", "חנינא", "הגדול", "ולא", "התיר", "לי", "לפסוק", "אלא", "לתינוקות", "של", "בית", "רבן", "הואיל", "ולהתלמד", "עשויין"]

def words : List String := paragraph5 ++ paragraph6
def enough (first second : Nat) := 3 ≤ first ∧ 3 ≤ second

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["ושמואל"]) else
  if p = «rav» then decide ((words.drop 0).take 3 = ["רב", "אמר", "דולג"]) else
  if p = «moses» then decide ((words.drop 13).take 1 = ["משה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 0).take 3 = ["רב", "אמר", "דולג"] ∧
     (words.drop 9).take 9 = ["כל", "פסוקא", "דלא", "פסקיה", "משה", "אנן", "לא", "פסקינן", "ליה"]) ∧
    (a+b = 5 → ¬ enough a b) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

theorem consequence (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     (words.drop 18).take 4 = ["ושמואל", "אמר", "פסקינן", "ליה"] ∧
     (words.drop 35).take 9 = ["ולא", "התיר", "לי", "לפסוק", "אלא", "לתינוקות", "של", "בית", "רבן"]) ∧
    (a+b = 5+1 → (enough a b ↔ a = 3 ∧ b = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.ShmuelAndTheFiveCreationVerses
