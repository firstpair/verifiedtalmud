import VerifiedTalmud.Catalog
/-! 36a:7–9. The first flag marks that the rival may be pregnant; the second that she is known not to be. Months are counted from the husband’s death: she would perform ḥalitza within nine months and marry after nine. -/
namespace Talmud.RivalWifeMaybePregnantNineMonths
open Catalog

def paragraph7 : List String := ["א\"ר", "אלעזר", "אפשר", "איתא", "להא", "דריש", "לקיש", "ולא", "תנן", "לה", "במתניתין", "נפק", "דק", "ואשכח", "דתנן", "האשה", "שהלך", "בעלה", "וצרתה", "למדינת", "הים", "ובאו", "ואמרו", "לה", "מת", "בעלך", "הרי", "זו", "לא", "תנשא", "ולא", "תתייבם", "עד", "שתדע", "שמא", "מעוברת", "היא", "צרתה"]
def paragraph8 : List String := ["בשלמא", "יבומי", "לא", "שמא", "יהא", "ולד", "בן", "קיימא", "ויפגע", "באיסור", "אשת", "אח", "דאורייתא", "אלא", "לא", "תחלוץ", "אמאי", "בשלמא", "תחלוץ", "בתוך", "ט'", "ותנשא", "בתוך", "ט'", "לא", "היינו", "ספק"]
def paragraph9 : List String := ["אלא", "תחלוץ", "בתוך", "תשעה", "ותנשא", "לאחר", "תשעה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev mayMarry (rivalMaybePregnant knownNotPregnant : Bool) := !rivalMaybePregnant || knownNotPregnant
abbrev marryAfter (months : Nat) : Prop := 9 < months

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["אלעזר", "אפשר", "איתא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["להא", "דריש", "לקיש"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 10 = ["הרי", "זו", "לא", "תנשא", "ולא", "תתייבם", "עד", "שתדע", "שמא", "מעוברת"]) ∧
    (mayMarry true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (m : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 65).take 7 = ["אלא", "תחלוץ", "בתוך", "תשעה", "ותנשא", "לאחר", "תשעה"]) ∧
    (m = 10 → marryAfter m) := by
  refine ⟨by decide, ?_⟩
  unfold marryAfter
  omega

end Talmud.RivalWifeMaybePregnantNineMonths
