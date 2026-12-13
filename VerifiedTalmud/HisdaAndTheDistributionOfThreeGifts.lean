import VerifiedTalmud.Catalog
/-! 132b:11–12. Count assignment slots and allow the same person to receive more than one gift. Replacing a single slot with several increases the count by the excess over one. With at least one slot for each of the first two gifts and at least two for the third, a total of four forces the stated pattern. The separate ox case need not have the same constraints. -/
namespace Talmud.HisdaAndTheDistributionOfThreeGifts
open Catalog

def paragraph11 : List String := ["ואמר", "רב", "חסדא", "זרוע", "לאחד", "וקבה", "לאחד", "לחיים", "לשנים", "איני", "והא", "כי", "אתא", "רב", "יצחק", "בר", "יוסף", "אמר", "במערבא", "פלגינן", "להו", "גרמא", "גרמא"]
def paragraph12 : List String := ["התם", "בדתורא"]

def words : List String := paragraph11 ++ paragraph12
def places (a b c : Nat) := a+b+c

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 13).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 3).take 6 = ["זרוע", "לאחד", "וקבה", "לאחד", "לחיים", "לשנים"] ∧
     (words.drop 19).take 4 = ["פלגינן", "להו", "גרמא", "גרמא"]) ∧
    (0 < a → places a 1 2 - places 1 1 2 = a-1) := by
  refine ⟨by decide, ?_⟩
  unfold places
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 7).take 2 = ["לחיים", "לשנים"] ∧
     (words.drop 23).take 2 = ["התם", "בדתורא"]) ∧
    (0 < a → 0 < b → 2 ≤ c → (places a b c = 4 ↔ a = 1 ∧ b = 1 ∧ c = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold places
  omega

end Talmud.HisdaAndTheDistributionOfThreeGifts
