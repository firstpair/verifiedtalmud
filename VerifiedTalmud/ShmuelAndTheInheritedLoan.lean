import VerifiedTalmud.Catalog
/-! 124b:7–9. Take p and i as the amounts of principal and interest in one ordinary share. The two treatments of the loan agree only if both components vanish. This compares multipliers at a fixed unit share. The proposed intermediate allocation has a gap of exactly the interest share from the fully doubled one. It is strictly intermediate if and only if each component is positive. -/
namespace Talmud.ShmuelAndTheInheritedLoan
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "בכור", "נוטל", "פי", "שנים", "במלוה", "למאן", "אילימא", "לרבנן", "השתא", "שבחא", "דאיתיה", "ברשותיה", "אמרי", "רבנן", "לא", "שקיל", "מלוה", "מבעיא"]
def paragraph8 : List String := ["אלא", "לרבי"]
def paragraph9 : List String := ["ואלא", "הא", "דתניא", "ירשו", "שטר", "חוב", "בכור", "נוטל", "פי", "שנים", "בין", "במלוה", "בין", "ברבית", "מני", "לא", "רבי", "ולא", "רבנן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def ordinary (p i : Nat) := p+i
def doubled (p i : Nat) := 2*p+2*i

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (p i : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 6 = ["אין", "בכור", "נוטל", "פי", "שנים", "במלוה"] ∧
     (words.drop 32).take 8 = ["בכור", "נוטל", "פי", "שנים", "בין", "במלוה", "בין", "ברבית"]) ∧
    (ordinary p i = doubled p i ↔ p = 0 ∧ i = 0) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary doubled
  omega

theorem consequence (p i : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 4 = ["בין", "במלוה", "בין", "ברבית"] ∧
     (words.drop 29).take 3 = ["ירשו", "שטר", "חוב"]) ∧
    (doubled p i-(2*p+i) = i ∧ ((ordinary p i < 2*p+i ∧ 2*p+i < doubled p i) ↔ 0 < p ∧ 0 < i)) := by
  refine ⟨by decide, ?_⟩
  unfold ordinary doubled
  omega

end Talmud.ShmuelAndTheInheritedLoan
