import VerifiedTalmud.Catalog
/-! 86a:8. The flags mark that the debtor has land and that he offers it to the creditor. Then he is told to sell it himself and pay in money. The flags mark that he was asked and that he affirmed the report. He answered no, so the ruling is not confirmed in Rava’s name here. -/
namespace Talmud.SellYourOwnLandAndPay
open Catalog

def words : List String := ["אמר", "ליה", "רב", "פפא", "לרב", "חמא", "ודאי", "דאמריתו", "משמיה", "דרבא", "האי", "מאן", "דמסקי", "ביה", "זוזי", "ואית", "ליה", "ארעא", "ואתא", "בעל", "חוב", "וקא", "תבע", "מיניה", "ואמר", "ליה", "זיל", "שקול", "מארעא", "אמרינן", "ליה", "זיל", "זבין", "את", "ואייתי", "הב", "ליה", "א\"ל", "לא"]

abbrev mustSellHimself (hasLand offersLand : Bool) : Bool := hasLand && offersLand
abbrev reported (asked affirmed : Bool) : Bool := asked && affirmed

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rav-hama» then decide ((words.drop 4).take 2 = ["לרב", "חמא"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["דרבא"]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 8 = ["אמרינן", "ליה", "זיל", "זבין", "את", "ואייתי", "הב", "ליה"]) ∧
    (mustSellHimself h o = true ↔ h = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 5 = ["ואייתי", "הב", "ליה", "א\"ל", "לא"]) ∧
    (reported a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SellYourOwnLandAndPay
