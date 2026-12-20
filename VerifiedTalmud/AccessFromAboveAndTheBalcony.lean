import VerifiedTalmud.Catalog
/-! 83b:12, 83b:13. In the mishna’s case record first the balcony and then the courtyard. Exactly ten handbreadths is assigned to the former and the two ranges are complementary. For a high place, the first interpretation makes the upper residents lower objects while the others throw. Shmuel favors lowering. In the reply residents are directly on the balcony, so both comparisons can give them preference. -/
namespace Talmud.AccessFromAboveAndTheBalcony
open Catalog

def paragraph12 : List String := ["תנן", "אנשי", "חצר", "ואנשי", "מרפסת", "ששכחו", "ולא", "עירבו", "כל", "שגבוה", "עשרה", "טפחים", "למרפסת", "פחות", "מכאן", "לחצר"]
def paragraph13 : List String := ["קא", "סלקא", "דעתך", "מאי", "מרפסת"]
def context83bp11 : List String := ["אמר", "רב", "שניהן", "אסורין", "ושמואל", "אמר", "נותנין", "אותו", "לזה", "שבשלשול", "שלזה", "תשמישו", "בנחת", "ולזה", "תשמישו", "בקשה", "וכל", "דבר", "שתשמישו", "לזה", "בנחת", "ולזה", "בקשה", "נותנים", "אותו", "לזה", "שתשמישו", "בנחת"]
def context84ap1 : List String := ["בני", "עלייה", "ומאי", "קרו", "לה", "מרפסת", "דקסלקי", "במרפסת", "אלמא", "כל", "לזה", "בשלשול", "ולזה", "בזריקה", "נותנין", "אותו", "לזה", "שבשלשול"]
def context84ap2 : List String := ["כדאמר", "רב", "הונא", "לאותן", "הדרים", "במרפסת", "ה\"נ", "לאותן", "הדרין", "במרפסת"]
def words : List String := paragraph12 ++ paragraph13

def allocation (h : Nat) := (decide (10 ≤ h),decide (h < 10))
def upperWins (aboveBalcony preferLowering : Bool) := !aboveBalcony || preferLowering

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context83bp11.drop 4).take 2 = ["ושמואל", "אמר"]) else
  if p = «rav» then decide ((context83bp11.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem ten (h : Nat) :
    ((words.drop 8).take 8 = ["כל", "שגבוה", "עשרה", "טפחים", "למרפסת", "פחות", "מכאן", "לחצר"]) ∧
    ((allocation h = (true,false) ↔ 10 ≤ h) ∧ (allocation h = (false,true) ↔ h < 10)) := by
  refine ⟨by decide, ?_⟩
  simp [allocation] <;> omega

theorem referent (u : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (context84ap1.drop 0).take 2 = ["בני", "עלייה"] ∧
     (context84ap2.drop 3).take 3 = ["לאותן", "הדרים", "במרפסת"] ∧
     (words.drop 16).take 5 = ["קא", "סלקא", "דעתך", "מאי", "מרפסת"]) ∧
    (upperWins u true ≠ upperWins u false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AccessFromAboveAndTheBalcony
