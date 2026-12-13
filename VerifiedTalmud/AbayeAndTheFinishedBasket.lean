import VerifiedTalmud.Catalog
/-! 74b:5. Take each of Rava’s and Abaye’s counts as the weight of a separate example. In an additive comparison, finishing the rims of all baskets raises the sum by twice the number of baskets. This is a comparison of counts, without combining acts into a single liability. For fixed counts of the three kinds of objects, equality of the sums forces equal counts of sewn rims. Thus the extra operation can be recovered from the totals if the mix of objects is known. -/
namespace Talmud.AbayeAndTheFinishedBasket
open Catalog

def words : List String := ["אמר", "רבא", "האי", "מאן", "דעבד", "חביתא", "חייב", "משום", "שבע", "חטאות", "תנורא", "חייב", "משום", "שמונה", "חטאות", "אמר", "אביי", "האי", "מאן", "דעבד", "חלתא", "חייב", "אחת", "עשרה", "חטאות", "ואי", "חייטיה", "לפומיה", "חייב", "שלש", "עשרה", "חטאות:"]

def total (jars ovens baskets sewn : Nat) := 7*jars+8*ovens+11*baskets+2*sewn

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  false

theorem textualCase (j o b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 10 = ["חביתא", "חייב", "משום", "שבע", "חטאות", "תנורא", "חייב", "משום", "שמונה", "חטאות"] ∧
     (words.drop 20).take 5 = ["חלתא", "חייב", "אחת", "עשרה", "חטאות"] ∧
     (words.drop 25).take 7 = ["ואי", "חייטיה", "לפומיה", "חייב", "שלש", "עשרה", "חטאות:"]) ∧
    (total j o b b = total j o b 0 + 2*b) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (j o b a c : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["חייב", "משום", "שבע", "חטאות"] ∧
     (words.drop 11).take 4 = ["חייב", "משום", "שמונה", "חטאות"] ∧
     (words.drop 28).take 4 = ["חייב", "שלש", "עשרה", "חטאות:"]) ∧
    (total j o b a = total j o b c ↔ a = c) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.AbayeAndTheFinishedBasket
