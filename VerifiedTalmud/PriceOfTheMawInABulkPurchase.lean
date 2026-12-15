import VerifiedTalmud.Catalog
/-! 132a:19. Represent the gift by its value in the first coordinate. The second records payment to the seller. Write the gross price as the remaining goods plus the gift to avoid any assumption about subtraction beyond the price. -/
namespace Talmud.PriceOfTheMawInABulkPurchase
open Catalog

def words : List String := ["אמר", "מכור", "לי", "בני", "מעיה", "של", "פרה", "והיו", "בהן", "מתנות", "נותנן", "לכהן", "ואינו", "מנכה", "לו", "מן", "הדמים", "לקחן", "הימנו", "במשקל", "נותנן", "לכהן", "ומנכה", "לו", "מן", "הדמים:"]

abbrev settlement (byWeight : Bool) (price gift : Nat) := (gift, if byWeight then price - gift else price)

theorem textualCase (p g : Nat) :
    ((words.drop 7).take 10 = ["והיו", "בהן", "מתנות", "נותנן", "לכהן", "ואינו", "מנכה", "לו", "מן", "הדמים"] ∧
     (words.drop 17).take 5 = ["לקחן", "הימנו", "במשקל", "נותנן", "לכהן"]) ∧
    ((settlement false p g).1 = (settlement true p g).1 ∧ (settlement false p g).2 = p) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence (n g : Nat) :
    ((words.drop 22).take 4 = ["ומנכה", "לו", "מן", "הדמים:"]) ∧
    ((settlement false (n+g) g).2 - (settlement true (n+g) g).2 = g) := by
  refine ⟨by decide, ?_⟩
  simp

end Talmud.PriceOfTheMawInABulkPurchase
