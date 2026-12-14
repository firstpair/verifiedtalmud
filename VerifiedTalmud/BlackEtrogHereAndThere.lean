import VerifiedTalmud.Catalog
/-! 36a:7. One that resembles a Kushi, a dark one outside Kush; an etrog that is not dark is fit wherever it grows. The flags mark Kush and dark color. A dark etrog is fit for them, in Kush, where etrogim are dark, and unfit for us. -/
namespace Talmud.BlackEtrogHereAndThere
open Catalog

def words : List String := ["אמר", "מר", "אתרוג", "כושי", "פסול", "והתניא", "כושי", "כשר", "דומה", "לכושי", "פסול", "אמר", "אביי", "כי", "תנן", "נמי", "מתני'", "דומה", "לכושי", "תנן", "רבא", "אמר", "לא", "קשיא", "הא", "לן", "והא", "להו"]

abbrev etrogFit (inKush blackColor : Bool) := !blackColor || inKush

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 12).take 3 = ["אביי", "כי", "תנן"]) else
  if p = «rava» then decide ((words.drop 20).take 3 = ["רבא", "אמר", "לא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["כושי", "כשר", "דומה", "לכושי", "פסול"]) ∧
    (etrogFit l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 4 = ["הא", "לן", "והא", "להו"]) ∧
    (etrogFit true b = true ∧ etrogFit false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BlackEtrogHereAndThere
