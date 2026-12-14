import VerifiedTalmud.Catalog
/-! 45a:4–5. The number counts cubits beyond the place he reached. The first clause allows two thousand cubits and no more, so the Gemara asks how the rescuers may return home. The first flag says home lies within two thousand cubits, the second that they carry weapons. They may return with their weapons, but only within the two thousand cubits; the weapons do not change the limit. -/
namespace Talmud.ReturningArmedWithinTheLimit
open Catalog

def paragraph4 : List String := ["וכל", "היוצאין", "להציל", "חוזרין", "למקומן:", "ואפי'", "טובא", "והא", "אמרת", "רישא", "אלפים", "אמה", "ותו", "לא"]
def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "שחוזרין", "בכלי", "זיין", "למקומן", "ומאי", "קושיא", "דילמא", "להציל", "שאני"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayReturn (cubits : Nat) : Bool := decide (cubits ≤ 2000)
abbrev permitted (withinLimit armed : Bool) : Bool := withinLimit

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 17).take 3 = ["אמר", "רב", "שחוזרין"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 7 = ["והא", "אמרת", "רישא", "אלפים", "אמה", "ותו", "לא"]) ∧
    (mayReturn 2000 = true ∧ mayReturn 2001 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 4 = ["שחוזרין", "בכלי", "זיין", "למקומן"]) ∧
    (permitted w a = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.ReturningArmedWithinTheLimit
