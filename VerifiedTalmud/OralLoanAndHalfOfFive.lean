import VerifiedTalmud.Catalog
/-! 48b:1–2. The first flag marks collection from heirs as against purchasers; the second marks an oral loan. Count in half-sela units: the full five sela are ten units and half of five is five units. Rabbi Yehuda requires even this part to be given. -/
namespace Talmud.OralLoanAndHalfOfFive
open Catalog

def paragraph1 : List String := ["לאו", "ככתובה", "בשטר", "דמיא", "ודכולי", "עלמא", "אית", "להו", "דרב", "פפא", "דאמר", "רב", "פפא", "מלוה", "על", "פה", "גובה", "מן", "היורשין", "ואינו", "גובה", "מן", "הלקוחות"]
def paragraph2 : List String := ["והכא", "בחמש", "ולא", "בחצי", "חמש", "קמיפלגי", "דר\"מ", "סבר", "חמש", "ולא", "חצי", "חמש", "ור'", "יהודה", "סבר", "חמש", "ואפי'", "חצי", "חמש"]

def words : List String := paragraph1 ++ paragraph2
abbrev collects (fromHeirs oral : Bool) := fromHeirs || !oral

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 3 = ["דאמר", "רב", "פפא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 3 = ["יהודה", "סבר", "חמש"]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 10 = ["מלוה", "על", "פה", "גובה", "מן", "היורשין", "ואינו", "גובה", "מן", "הלקוחות"]) ∧
    (collects h o = false ↔ h = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (full part : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 4 = ["חמש", "ולא", "חצי", "חמש"]) ∧
    (full = 10 → 2 * part = full → part = 5 ∧ part < full) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OralLoanAndHalfOfFive
