import VerifiedTalmud.Catalog
/-! 76b:12–13. The baraita derives from “and you shall take” that the shewbread grain may be bought even as wheat kernels, but not for other meal offerings. The first flag marks the shewbread, the second a purchase as kernels. Rabbi Elazar (ben Pedat, the Amora; assumed from the context) explains “because of the sparing”: the Torah spares the money of Israel, so for the shewbread any purchase is allowed. -/
namespace Talmud.KernelsForTheShewbread
open Catalog

def paragraph12 : List String := ["ומנין", "שאפילו", "חיטין", "תלמוד", "לומר", "ולקחת", "מכל", "מקום", "יכול", "אף", "בשאר", "מנחות", "כן", "תלמוד", "לומר", "אותה", "מפני", "החיסחון"]
def paragraph13 : List String := ["(אמר", "רבי", "אלעזר)", "מאי", "מפני", "החיסחון", "אמר", "רבי", "אלעזר", "התורה", "חסה", "על", "ממונן", "של", "ישראל", "היכא", "רמיזא", "דכתיב", "(במדבר", "כ,", "ח)", "והשקית", "את", "העדה", "ואת", "בעירם:"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayBuy (shewbread asKernels : Bool) : Bool := shewbread || !asKernels

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 3 = ["ומנין", "שאפילו", "חיטין"]) ∧
    (mayBuy true true = true ∧ mayBuy false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 27).take 6 = ["התורה", "חסה", "על", "ממונן", "של", "ישראל"]) ∧
    (mayBuy true k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KernelsForTheShewbread
