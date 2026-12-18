import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SeaPrecedence
open Catalog

/- SOURCE: Sotah 37a:1–3.
MODELING: Benjamin is the tribe named for the biblical son of Jacob, distinct from the Bava Batra steward. Compare entry priority of Benjamin’s tribe and Nahshon leading Judah. Assume one comparison clock and strict priority for the reported first entry. -/

def first (speaker entrant : Person) (b n : Nat) :=
  (speaker=«rabbi-meir» ∧ entrant=«benjamin» ∧ b<n) ∨
  (speaker=«rabbi-yehudah-b-ilai» ∧ entrant=«nachshon-ben-aminadav» ∧ n<b)

def attribution3 : List String := ["אמר", "לו", "רבי", "יהודה", "לא", "כך", "היה", "מעשה", "אלא", "זה", "אומר", "אין", "אני", "יורד", "תחילה", "לים", "וזה", "אומר", "אין", "אני", "יורד", "תחילה", "לים", "קפץ", "נחשון", "בן", "עמינדב", "וירד", "לים", "תחילה", "שנאמר", "(הושע", "יב,", "א)", "סבבוני", "בכחש", "אפרים", "ובמרמה", "בית", "ישראל", "ויהודה", "עוד", "רד", "עם", "אל"]

def participant (p : Person) : Bool :=
  if p = «amminadab» then decide ((attribution3.drop 25).take 2 = ["בן", "עמינדב"]) else
  false

theorem incompatible (b n : Nat) :
    (participant «amminadab» = true) ∧
    (¬(first «rabbi-meir» «benjamin» b n ∧
      first «rabbi-yehudah-b-ilai» «nachshon-ben-aminadav» b n)) := by
  refine ⟨by decide, ?_⟩
  have e : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold first
  grind

theorem exhaustive (b n : Nat) :
    (participant «amminadab» = true) ∧
    ((first «rabbi-meir» «benjamin» b n ∨
     first «rabbi-yehudah-b-ilai» «nachshon-ben-aminadav» b n) ↔ b≠n) := by
  refine ⟨by decide, ?_⟩
  unfold first
  grind

theorem shift (p e : Person) (b n k : Nat) :
    (participant «amminadab» = true) ∧
    (first p e (b+k) (n+k) ↔ first p e b n) := by
  refine ⟨by decide, ?_⟩
  simp [first]

end Talmud.SeaPrecedence
