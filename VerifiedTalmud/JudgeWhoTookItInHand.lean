import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:9–10. The non-expert judge pays because he took the item from one litigant and gave it to the other by hand. The flags mark an expert of the court and handling by hand. The creditor held a pledge and the judge took it from him; merely saying “you are exempt” would not be handling. The flags mark taking the pledge and saying “exempt”. -/
namespace Talmud.JudgeWhoTookItInHand
open Catalog

def paragraph9 : List String := ["גמ'", "לימא", "תנן", "סתמא", "כר'", "מאיר", "דדאין", "דינא", "דגרמי", "א\"ר", "אילעא", "אמר", "רב", "כגון", "שנשא", "ונתן", "ביד"]
def paragraph10 : List String := ["בשלמא", "חייב", "את", "הזכאי", "כגון", "שנשא", "ונתן", "ביד", "אלא", "זיכה", "את", "החייב", "היכי", "דמי", "אי", "דאמר", "ליה", "פטור", "אתה", "והא", "לא", "נשא", "ונתן", "ביד", "אמר", "רבינא", "כגון", "שהיה", "לו", "משכון", "ונטלו", "הימנו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev paysFromHome (expert handled : Bool) : Bool := !expert && handled
abbrev acquittalDamage (tookPledge saidExempt : Bool) : Bool := tookPledge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["מאיר", "דדאין"]) else
  if p = «rabbi-ilaa» then decide ((words.drop 10).take 2 = ["אילעא", "אמר"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "כגון"]) else
  if p = «ravina-(i)» then decide ((words.drop 41).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     inPassage «rav» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 4 = ["כגון", "שנשא", "ונתן", "ביד"]) ∧
    (paysFromHome false true = true ∧ paysFromHome true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     inPassage «rav» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 43).take 6 = ["כגון", "שהיה", "לו", "משכון", "ונטלו", "הימנו:"]) ∧
    (acquittalDamage true s = true ∧ acquittalDamage false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JudgeWhoTookItInHand
