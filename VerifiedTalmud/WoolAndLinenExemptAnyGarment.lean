import VerifiedTalmud.Catalog
/-! 39b:11–12. The first flag marks fringes of wool or linen, the second fringes of the garment’s own kind. Wool and linen fringes exempt every garment. Fringes of other kinds exempt only a garment of their own kind; the second flag decides. -/
namespace Talmud.WoolAndLinenExemptAnyGarment
open Catalog

def paragraph11 : List String := ["אי", "משום", "הא", "לא", "איריא", "כדרבא", "דרבא", "רמי", "כתיב", "הכנף", "מין", "כנף", "וכתיב", "צמר", "ופשתים"]
def paragraph12 : List String := ["הא", "כיצד", "צמר", "ופשתים", "פוטרין", "בין", "במינן", "בין", "שלא", "במינן", "שאר", "מינין", "במינן", "פוטרין", "שלא", "במינן", "אין", "פוטרין"]

def words : List String := paragraph11 ++ paragraph12
abbrev exempts (woolOrLinen sameKind : Bool) : Bool := woolOrLinen || sameKind

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 2 = ["דרבא", "רמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 7 = ["כתיב", "הכנף", "מין", "כנף", "וכתיב", "צמר", "ופשתים"]) ∧
    (exempts true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 4 = ["שאר", "מינין", "במינן", "פוטרין"]) ∧
    (exempts false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WoolAndLinenExemptAnyGarment
