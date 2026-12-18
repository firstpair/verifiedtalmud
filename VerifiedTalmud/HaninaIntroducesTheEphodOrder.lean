import VerifiedTalmud.Catalog
import VerifiedTalmud.SonsOfLeahInBirthOrder
/-! 36a:14. Read the introduction with Sotah 36b:1–2. The first words reject the order of Numbers. The account instead follows Exodus and places six names on the first stone. The continuation places one son of Rachel at either end of the second stone. Assuming equal totals, solve for the number of intervening sons of the handmaids. -/
namespace Talmud.HaninaIntroducesTheEphodOrder
open Catalog

def words : List String := ["רבי", "חנינא", "בן", "גמליאל", "אומר"]

abbrev first1365 := Talmud.SonsOfLeahInBirthOrder.firstStone
abbrev second1365 := Talmud.SonsOfLeahInBirthOrder.secondStone
abbrev names1365 := Talmud.SonsOfLeahInBirthOrder.paragraph1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 0).take 4 = ["רבי", "חנינא", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 0).take 5 = ["רבי", "חנינא", "בן", "גמליאל", "אומר"]) ∧
    (names1365.take 5 = ["לא","כדרך","שחלוקין","בחומש","הפקודים"] ∧ first1365 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     (words.drop 2).take 3 = ["בן", "גמליאל", "אומר"]) ∧
    (second1365 2 n = first1365 ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold second1365 first1365 Talmud.SonsOfLeahInBirthOrder.secondStone Talmud.SonsOfLeahInBirthOrder.firstStone
  omega

end Talmud.HaninaIntroducesTheEphodOrder
