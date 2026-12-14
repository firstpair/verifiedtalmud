import VerifiedTalmud.Catalog
/-! 79a:2–3. The first flag says the roof has a railing, the second that the bill is within three handbreadths of the roof. Shmuel needs the railing; Avimi’s answer needs the nearness instead. Either makes the airspace secured. Anything less than three handbreadths from the roof counts as the roof. Ulla bar Menashya, who reports Avimi, has no catalog entry. -/
namespace Talmud.RoofRailingAndThreeHandbreadths
open Catalog

def paragraph2 : List String := ["גמ׳", "והא", "לא", "מינטר", "אמר", "רב", "יהודה", "אמר", "שמואל", "בגג", "שיש", "לו", "מעקה", "עסקינן"]
def paragraph3 : List String := ["עולא", "בר", "מנשיא", "משמיה", "דאבימי", "אמר", "הכא", "בפחות", "משלשה", "סמוך", "לגג", "עסקינן", "דכל", "פחות", "משלשה", "סמוך", "לגג", "כגג", "דמי:"]

def words : List String := paragraph2 ++ paragraph3
abbrev divorcedAtRoof (railing nearRoof : Bool) := railing || nearRoof
abbrev asRoof (handbreadths : Nat) : Bool := decide (handbreadths < 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 3 = ["אמר", "שמואל", "בגג"]) else
  if p = «avimi» then decide ((words.drop 17).take 2 = ["משמיה", "דאבימי"]) else
  false

theorem textualCase (r n : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 9).take 5 = ["בגג", "שיש", "לו", "מעקה", "עסקינן"]) ∧
    (divorcedAtRoof r n = false ↔ r = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases n <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «avimi» = true ∧
     (words.drop 26).take 6 = ["דכל", "פחות", "משלשה", "סמוך", "לגג", "כגג"]) ∧
    (asRoof 2 = true ∧ asRoof 3 = false ∧ divorcedAtRoof false (asRoof 2) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoofRailingAndThreeHandbreadths
