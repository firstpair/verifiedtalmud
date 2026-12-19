import VerifiedTalmud.Catalog
/-! 5b:1. Yes. The woman you gave me. -/
namespace Talmud.UngratefulSons
open Catalog

def words : List String := ["בלחם", "הקלוקל", "בני", "כפויי", "טובה", "דכתיב", "(בראשית", "ג,", "יב)", "האשה", "אשר", "נתתה", "עמדי", "היא", "נתנה", "לי", "מן", "העץ", "ואוכל"]

abbrev ungrateful3818 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["בלחם", "הקלוקל", "בני", "כפויי", "טובה"]) ∧
    (ungrateful3818 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 10 = ["האשה", "אשר", "נתתה", "עמדי", "היא", "נתנה", "לי", "מן", "העץ", "ואוכל"]) ∧
    (ungrateful3818 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UngratefulSons
