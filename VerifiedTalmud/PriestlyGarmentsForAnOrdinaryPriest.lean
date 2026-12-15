import VerifiedTalmud.Catalog
/-! 60a:2–3. The first flag marks Rabbi Dosa’s view, the second garments worn on Yom Kippur. The Rabbis require them to be stored away. They are fit for an ordinary priest, so they need not be stored away. -/
namespace Talmud.PriestlyGarmentsForAnOrdinaryPriest
open Catalog

def paragraph2 : List String := ["הניחא", "לרבנן", "דאמרי", "והניחם", "שם", "מלמד", "שטעונין", "גניזה"]
def paragraph3 : List String := ["אלא", "לרבי", "דוסא", "דאמר", "בגדי", "כהונה", "ראוין", "הן", "לכהן", "הדיוט", "מאי", "איכא", "למימר"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustBeStored (followsDosa worn : Bool) : Bool := worn && !followsDosa

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 9).take 2 = ["לרבי", "דוסא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 3).take 5 = ["והניחם", "שם", "מלמד", "שטעונין", "גניזה"]) ∧
    (mustBeStored false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 12).take 6 = ["בגדי", "כהונה", "ראוין", "הן", "לכהן", "הדיוט"]) ∧
    (mustBeStored true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestlyGarmentsForAnOrdinaryPriest
