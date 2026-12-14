import VerifiedTalmud.Catalog
/-! 36a:17–18. The first flag marks that he designates it as an eiruv, the second that it is fit before dark. A flask filled by a tevul yom from untithed wine becomes fit only at nightfall; as teruma of the tithe the declaration takes effect then. The flags are as above. As an eiruv he has said nothing, since the contents are not fit before dark. Rava infers that the eiruv is acquired at the end of the day, when the food must already be fit. -/
namespace Talmud.TevulYomFlaskForEiruv
open Catalog

def paragraph17 : List String := ["תנן", "התם", "לגין", "טבול", "יום", "שמלאו", "מן", "החבית", "של", "מעשר", "טבל", "ואמר", "הרי", "זה", "תרומת", "מעשר", "לכשתחשך", "דבריו", "קיימין"]
def paragraph18 : List String := ["ואם", "אמר", "עירבו", "לי", "בזה", "לא", "אמר", "כלום", "אמר", "רבא", "זאת", "אומרת", "סוף", "היום", "קונה", "עירוב"]

def words : List String := paragraph17 ++ paragraph18
abbrev takesEffect (forEiruv readyBeforeDark : Bool) := !forEiruv || readyBeforeDark

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 27).take 3 = ["אמר", "רבא", "זאת"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 8 = ["ואמר", "הרי", "זה", "תרומת", "מעשר", "לכשתחשך", "דבריו", "קיימין"]) ∧
    (takesEffect false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (x : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 8 = ["ואם", "אמר", "עירבו", "לי", "בזה", "לא", "אמר", "כלום"]) ∧
    (takesEffect true false = false ∧ takesEffect true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TevulYomFlaskForEiruv
