import VerifiedTalmud.Catalog
/-! 17a:15–16. The first flag says the couple merit, the second that the person is the woman. When they merit, the Divine Presence (yod and heh) rests between them, and no fire consumes either. In אשה the letters of fire, alef and shin, are adjacent; in איש they are separated by yod. If they do not merit, the woman’s fire is immediate, the man’s is not. -/
namespace Talmud.FireBetweenManAndWoman
open Catalog

def paragraph15 : List String := ["דריש", "ר\"ע", "איש", "ואשה", "זכו", "שכינה", "ביניהן", "לא", "זכו", "אש", "אוכלתן"]
def paragraph16 : List String := ["אמר", "רבא", "ודאשה", "עדיפא", "מדאיש", "(מ\"ט)", "האי", "מצרף", "והאי", "לא", "מצרף"]

def words : List String := paragraph15 ++ paragraph16
abbrev fireImmediate (merit isWoman : Bool) : Bool := !merit && isWoman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["דריש", "ר\"ע"]) else
  if p = «rava» then decide ((words.drop 11).take 3 = ["אמר", "רבא", "ודאשה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 9 = ["איש", "ואשה", "זכו", "שכינה", "ביניהן", "לא", "זכו", "אש", "אוכלתן"]) ∧
    (fireImmediate true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 5 = ["האי", "מצרף", "והאי", "לא", "מצרף"]) ∧
    (fireImmediate false true = true ∧ fireImmediate false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.FireBetweenManAndWoman
