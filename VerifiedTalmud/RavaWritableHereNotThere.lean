import VerifiedTalmud.Catalog
/-! 72b:1–2. First flag: the debtor admits writing it; second: it bears witnesses’ signatures. An admitted note needs no ratification and collects from liened property. Flags: the matter could be written in a document there; it could be written here. Rava: there it is a writable matter, here it is not, so the cases differ. -/
namespace Talmud.RavaWritableHereNotThere
open Catalog

def paragraph1 : List String := ["מודה", "בשטר", "שכתבו", "אינו", "צריך", "לקיימו", "וגובה", "מנכסים", "משועבדים"]
def paragraph2 : List String := ["אמר", "ליה", "רבא", "מי", "דמי", "התם", "ניתן", "להכתב", "הכא", "לא", "ניתן", "להכתב"]

def words : List String := paragraph1 ++ paragraph2
abbrev needsRatify (admits witnessed : Bool) : Bool := !admits && witnessed
abbrev comparable (writableThere writableHere : Bool) : Bool := writableThere == writableHere

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["מודה", "בשטר", "שכתבו", "אינו", "צריך", "לקיימו"]) ∧
    (needsRatify true w = false ∧ needsRatify false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 6 = ["ניתן", "להכתב", "הכא", "לא", "ניתן", "להכתב"]) ∧
    (comparable true false = false ∧ comparable true true = true ∧ comparable a a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavaWritableHereNotThere
