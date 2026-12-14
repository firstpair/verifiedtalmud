import VerifiedTalmud.Catalog
/-! 69a:2–3. The first flag puts the vestments under the head; the second records that the set includes the belt of wool and linen. Rav Mesharshiya’s inference about tefillin is not modeled. Lying on the belt would be a benefit from mixed fibers even if benefit from vestments is allowed. -/
namespace Talmud.VestmentsBesideTheHead
open Catalog

def paragraph2 : List String := ["פושטין", "ומקפלין", "ומניחין", "אותן", "תחת", "ראשיהן", "שמעת", "מינה", "בגדי", "כהונה", "ניתנו", "ליהנות", "בהן", "אמר", "רב", "פפא", "לא", "תימא", "תחת", "ראשיהן", "אלא", "אימא", "כנגד", "ראשיהן", "אמר", "רב", "משרשיא", "שמעת", "מינה", "תפילין", "מן", "הצד", "שפיר", "דמי"]
def paragraph3 : List String := ["הכי", "נמי", "מסתברא", "דכנגד", "ראשיהן", "דאי", "סלקא", "דעתך", "תחת", "ראשיהן", "ותיפוק", "לי", "משום", "כלאים", "דהא", "איכא", "אבנט", "ונהי", "נמי", "דניתנו", "ליהנות", "בהן", "הא", "מתהני", "מכלאים"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayRest (underHead mixedFibers : Bool) := !(underHead && mixedFibers)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["רב", "פפא"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 25).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 16).take 8 = ["לא", "תימא", "תחת", "ראשיהן", "אלא", "אימא", "כנגד", "ראשיהן"]) ∧
    (mayRest u true = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 44).take 7 = ["ותיפוק", "לי", "משום", "כלאים", "דהא", "איכא", "אבנט"]) ∧
    (mayRest true k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.VestmentsBesideTheHead
