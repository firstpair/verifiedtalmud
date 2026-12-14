import VerifiedTalmud.Catalog
/-! 32b:9–10. No; the first flag marks that his identity became known, the second that a speaker’s words came true. Read: only he whose words came true is a nazirite; the flags mark fulfillment and the emended reading. -/
namespace Talmud.RetreatingPasserbyAndTheNazirVow
open Catalog

def paragraph9 : List String := ["הרתיע", "לאחוריו", "אינו", "נזיר", "ר\"ש", "אומר", "יאמר", "אם", "היה", "כדברי", "הריני", "נזיר", "חובה", "ואם", "לאו", "הריני", "נזיר", "נדבה:"]
def paragraph10 : List String := ["גמ׳", "מי", "שלא", "נתקיימו", "דבריו", "אמאי", "הוי", "נזיר", "אמר", "רב", "יהודה", "אימא", "מי", "שנתקיימו", "דבריו"]

def words : List String := paragraph9 ++ paragraph10
abbrev bound (identityKnown fulfilled : Bool) := identityKnown && fulfilled
abbrev isNazir (wordsFulfilled emended : Bool) := if emended then wordsFulfilled else !wordsFulfilled

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 28).take 2 = ["יהודה", "אימא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["הרתיע", "לאחוריו", "אינו", "נזיר"]) ∧
    (bound false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 4 = ["אימא", "מי", "שנתקיימו", "דבריו"]) ∧
    (isNazir w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RetreatingPasserbyAndTheNazirVow
