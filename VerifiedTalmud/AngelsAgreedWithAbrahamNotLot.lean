import VerifiedTalmud.Catalog
/-! 86b:21. The first flag marks Abraham as host, the second that he asked them to stay. The angels agreed at once: “So do, as you have said” (Genesis 18:5). The flags are as before. With Lot they first refused, so the Gemara asks what was different about him. -/
namespace Talmud.AngelsAgreedWithAbrahamNotLot
open Catalog

def words : List String := ["מאי", "שנא", "לגבי", "אברהם", "דכתיב", "(בראשית", "יח,", "ה)", "כן", "תעשה", "כאשר", "דברת", "ומאי", "שנא", "לגבי", "לוט", "דכתיב"]

abbrev agreedAtOnce (isAbraham asked : Bool) : Bool := isAbraham && asked

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 3).take 1 = ["אברהם"]) else
  if p = «lot» then decide ((words.drop 15).take 1 = ["לוט"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «lot» = true ∧
     (words.drop 8).take 4 = ["כן", "תעשה", "כאשר", "דברת"]) ∧
    (agreedAtOnce true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «lot» = true ∧
     (words.drop 12).take 4 = ["ומאי", "שנא", "לגבי", "לוט"]) ∧
    (agreedAtOnce false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AngelsAgreedWithAbrahamNotLot
