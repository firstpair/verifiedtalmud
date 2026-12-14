import VerifiedTalmud.Catalog
/-! 9b:2–4. The flags mark the two disputed months as full. When both are deficient, as Ulla’s eight deficient months allow, the offset is zero. One full and one deficient shifts it by one day. -/
namespace Talmud.RoshHashanaAfterTheWaving
open Catalog

def paragraph2 : List String := ["מיתיבי", "אין", "עצרת", "חלה", "אלא", "ביום", "הנף", "ואין", "ר\"ה", "חלה", "אלא", "או", "ביום", "הנף", "או", "לאור", "עיבורו", "בשלמא", "לעולא", "דשמונה", "חסירין", "עבדינן", "מעוברין", "לא", "עבדינן", "משכחת", "לה"]
def paragraph3 : List String := ["שניהן", "חסר", "ביום", "הנף"]
def paragraph4 : List String := ["אחד", "מלא", "ואחד", "חסר", "לאור", "עיבורו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev rhOffset (firstFull secondFull : Bool) : Nat := (if firstFull then 1 else 0) + (if secondFull then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 18).take 1 = ["לעולא"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     (words.drop 27).take 4 = ["שניהן", "חסר", "ביום", "הנף"]) ∧
    (rhOffset false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 31).take 6 = ["אחד", "מלא", "ואחד", "חסר", "לאור", "עיבורו"]) ∧
    (rhOffset true false = 1 ∧ rhOffset false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoshHashanaAfterTheWaving
