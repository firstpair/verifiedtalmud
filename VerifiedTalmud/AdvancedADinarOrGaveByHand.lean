import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 63b:9–11. The first flag marks that he advanced the shopkeeper a dinar, the second that he took the food and gave it by hand. Either one makes his payment a payment for forbidden produce. Rav Ashi has him take and give by hand. Without either case there is no concern. Rav Kahana, who reported to Rav Zevid, is not identified here. -/
namespace Talmud.AdvancedADinarOrGaveByHand
open Catalog

def paragraph9 : List String := ["אלא", "הכא", "אמאי", "חושש", "משום", "שביעית", "הא", "לא", "מייחד", "שיעבודיה", "הכא", "אמר", "רב", "פפא", "כגון", "שהקדים", "לו", "דינר"]
def paragraph10 : List String := ["אמר", "רב", "כהנא", "אמריתה", "לשמעתא", "קמיה", "דרב", "זביד", "מנהרדעא", "א\"ל", "אי", "הכי", "אדתני", "צאו", "ואכלו", "צאו", "ושתו", "ואני", "פורע", "צאו", "ואכלו", "צאו", "ושתו", "ואני", "מחשב", "מיבעי", "ליה", "א\"ל", "תני", "צאו", "ואני", "מחשב"]
def paragraph11 : List String := ["רב", "אשי", "אמר", "כגון", "שנטל", "ונתן", "ביד", "א\"ל", "רב", "יימר", "לרב", "אשי", "אי", "הכי", "אדתני", "צאו", "ואכלו", "צאו", "ושתו", "טלו", "ואכלו", "טלו", "ושתו", "מיבעי", "ליה", "א\"ל", "תני", "טלו", "ואכלו", "טלו", "ושתו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev concerned (advancedDinar tookByHand : Bool) : Bool := advancedDinar || tookByHand

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 11).take 4 = ["אמר", "רב", "פפא", "כגון"]) else
  if p = «rav-zevid-of-nehardea» then decide ((words.drop 24).take 3 = ["דרב", "זביד", "מנהרדעא"]) else
  if p = «rav-ashi» then decide ((words.drop 50).take 4 = ["רב", "אשי", "אמר", "כגון"]) else
  if p = «rav-yeimar» then decide ((words.drop 58).take 4 = ["רב", "יימר", "לרב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yeimar» = true ∧
     (words.drop 14).take 4 = ["כגון", "שהקדים", "לו", "דינר"]) ∧
    (concerned true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-zevid-of-nehardea» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-yeimar» = true ∧
     (words.drop 53).take 4 = ["כגון", "שנטל", "ונתן", "ביד"]) ∧
    (concerned d true = true ∧ (concerned d h = false ↔ d = false ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases h <;> decide

end Talmud.AdvancedADinarOrGaveByHand
