import VerifiedTalmud.Catalog
/-! 34b:3–4. The flags mark spilling seed and unnatural intercourse. Er and Onan had intercourse in an unnatural manner; during nursing it is in the natural manner, so it resembles them only in the spilling. “And He killed him also”: Er died the same death as Onan, so he committed the same sin. -/
namespace Talmud.ErAndOnanAndTheSameDeath
open Catalog

def paragraph3 : List String := ["כמעשה", "ער", "ואונן", "ולא", "כמעשה", "ער", "ואונן", "כמעשה", "ער", "ואונן", "דכתיב", "(בראשית", "לח,", "ט)", "והיה", "אם", "בא", "אל", "אשת", "אחיו", "ושחת", "ארצה", "ולא", "כמעשה", "ער", "ואונן", "דאילו", "התם", "שלא", "כדרכה", "והכא", "כדרכה"]
def paragraph4 : List String := ["בשלמא", "אונן", "דכתיב", "ביה", "ושחת", "ארצה", "אלא", "ער", "מנלן", "אמר", "רב", "נחמן", "בר", "יצחק", "דכתיב", "(בראשית", "לח,", "י)", "וימת", "גם", "אותו", "אף", "הוא", "באותו", "מיתה", "מת", "בשלמא", "אונן", "משום", "לא", "לו", "יהיה", "הזרע", "אלא", "ער", "מ\"ט", "עבד", "הכי", "כדי", "שלא", "תתעבר", "ויכחיש", "יפיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev likeErOnan (spilling unnatural : Bool) : Bool := spilling && unnatural
abbrev sameSin (sameDeath onanSinned : Bool) : Bool := sameDeath && onanSinned

def inPassage (p : Person) : Bool :=
  if p = «er-(firstborn-son-of-judah)» then decide ((words.drop 1).take 1 = ["ער"]) else
  if p = «onan» then decide ((words.drop 2).take 1 = ["ואונן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 42).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «er-(firstborn-son-of-judah)» = true ∧
     inPassage «onan» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 26).take 6 = ["דאילו", "התם", "שלא", "כדרכה", "והכא", "כדרכה"]) ∧
    (likeErOnan s false = false ∧ likeErOnan true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «er-(firstborn-son-of-judah)» = true ∧
     inPassage «onan» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 50).take 8 = ["וימת", "גם", "אותו", "אף", "הוא", "באותו", "מיתה", "מת"]) ∧
    (sameSin true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ErAndOnanAndTheSameDeath
