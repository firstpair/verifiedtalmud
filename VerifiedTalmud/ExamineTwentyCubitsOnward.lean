import VerifiedTalmud.Catalog
/-! 65a:1–2. From that spot twenty cubits more: a corpse at 20 extends the search to 40. Flags: newly found, died naturally, lying normally. Each word of the mishna excludes the opposite. -/
namespace Talmud.ExamineTwentyCubitsOnward
open Catalog

def paragraph1 : List String := ["בודק", "הימנו", "ולהלן", "עשרים", "אמה", "מצא", "אחד", "בסוף", "עשרים", "אמה", "בודק", "הימנו", "ולהלן", "עשרים", "אמה", "שרגלים", "לדבר", "שאילו", "תחילה", "מצאו", "נוטלו", "ואת", "תפוסתו:"]
def paragraph2 : List String := ["גמ׳", "אמר", "רב", "יהודה", "מצא", "פרט", "למצוי", "מת", "פרט", "להרוג", "מושכב", "פרט", "ליושב", "כדרכו", "פרט", "לשראשו", "מונח", "בין", "ירכותיו"]

def words : List String := paragraph1 ++ paragraph2
abbrev reach (foundAt : Nat) : Nat := foundAt + 20
abbrev graveyard (newlyFound naturalDeath lying : Bool) : Bool := newlyFound && naturalDeath && lying

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 25).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (f : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 10 = ["מצא", "אחד", "בסוף", "עשרים", "אמה", "בודק", "הימנו", "ולהלן", "עשרים", "אמה"]) ∧
    (f = 20 → reach f = 40) := by
  refine ⟨by decide, ?_⟩
  unfold reach
  omega

theorem consequence (n d l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 27).take 9 = ["מצא", "פרט", "למצוי", "מת", "פרט", "להרוג", "מושכב", "פרט", "ליושב"]) ∧
    (graveyard n d l = true ↔ n = true ∧ d = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> cases l <;> decide

end Talmud.ExamineTwentyCubitsOnward
