import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 106a:6. The flag marks confession of his own accord. With a principal of 100, witnesses make him pay only 100. He pays the principal and a fifth, reckoned from outside: with 100 the added fifth is 25, a fifth of the 125 total. The guilt offering is not counted. -/
namespace Talmud.DepositOathPrincipalAndFifth
open Catalog

def words : List String := ["יתיב", "רב", "נחמן", "וקאמר", "להא", "שמעתא", "איתיביה", "רב", "אחא", "בר", "מניומי", "לרב", "נחמן", "היכן", "פקדוני", "א\"ל", "אבד", "משביעך", "אני", "ואמר", "אמן", "והעדים", "מעידים", "אותו", "שאכלו", "משלם", "את", "הקרן", "הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם"]

abbrev payment (confessed : Bool) (principal : Nat) : Nat := if confessed then principal + principal / 4 else principal

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["יתיב", "רב", "נחמן"]) else
  if p = «rav-aha-b-rav-minyomi» then decide ((words.drop 6).take 5 = ["איתיביה", "רב", "אחא", "בר", "מניומי"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-aha-b-rav-minyomi» = true ∧
     (words.drop 21).take 7 = ["והעדים", "מעידים", "אותו", "שאכלו", "משלם", "את", "הקרן"]) ∧
    (payment false 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-aha-b-rav-minyomi» = true ∧
     (words.drop 28).take 6 = ["הודה", "מעצמו", "משלם", "קרן", "וחומש", "ואשם"]) ∧
    (payment true 100 = 125 ∧ payment true 100 / 5 = payment true 100 - payment false 100) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DepositOathPrincipalAndFifth
