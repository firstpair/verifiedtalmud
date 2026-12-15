import VerifiedTalmud.Catalog
/-! 16b:2. The first flag marks the words “from now”, the second that he then bought it. Once he buys it, the buyer acquires it. Without the purchase (second flag false) there is nothing to acquire, even with the words “from now”. -/
namespace Talmud.FieldIWillBuyIsYoursFromNow
open Catalog

def words : List String := ["אמר", "רב", "הונא", "אמר", "רב", "האומר", "לחברו", "שדה", "שאני", "לוקח", "לכשאקחנה", "קנויה", "לך", "מעכשיו", "קנה"]

abbrev acquired (fromNow afterBought : Bool) : Bool := fromNow && afterBought

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["לכשאקחנה", "קנויה", "לך", "מעכשיו", "קנה"]) ∧
    (acquired true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 5 = ["האומר", "לחברו", "שדה", "שאני", "לוקח"]) ∧
    (acquired f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FieldIWillBuyIsYoursFromNow
