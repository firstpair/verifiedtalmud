import VerifiedTalmud.Catalog
/-! 42b:7. The four words describing the purchase are identical. The earlier clause inserts a negative immediately before the same two-word expression of obligation. Compare the five-word phrases identifying the source of the vinegar. The first four words recur, but the final noun changes from a drink made with grape residue to wine. -/
namespace Talmud.YehudahAndTheTwoVinegarPresumptions
open Catalog

def words : List String := ["תניא", "אמר", "רבי", "יהודה", "ביהודה", "בראשונה", "הלוקח", "חומץ", "מעם", "הארץ", "אינו", "צריך", "לעשר", "מפני", "שחזקה", "אינו", "בא", "אלא", "מן", "התמד", "ועכשיו", "הלוקח", "חומץ", "מעם", "הארץ", "צריך", "לעשר", "שחזקתו", "אינו", "בא", "אלא", "מן", "היין"]

def buyer (i : Nat) := (words.drop i).take 4
def first := 6
def later := 21

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 7 = ["הלוקח", "חומץ", "מעם", "הארץ", "אינו", "צריך", "לעשר"] ∧
     (words.drop 21).take 6 = ["הלוקח", "חומץ", "מעם", "הארץ", "צריך", "לעשר"]) ∧
    (buyer first = buyer later ∧ (words.drop (first+5)).take 2 = (words.drop (later+4)).take 2 ∧ words[first+4]? ≠ words[later+4]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 5 = ["אינו", "בא", "אלא", "מן", "התמד"] ∧
     (words.drop 28).take 5 = ["אינו", "בא", "אלא", "מן", "היין"]) ∧
    (let a := 15; let b := 28; buyer a = buyer b ∧ words[a+4]? ≠ words[b+4]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YehudahAndTheTwoVinegarPresumptions
