import VerifiedTalmud.Catalog
/-! 70b:1, 70b:10. Rabbi Yosei reports both orders for Ḥalafta and Rabbi Yoḥanan ben Nuri. They accept aggregation of three pairs each covering one year. For Rabbi Akiva’s objection ask whether a single pair covers the whole matter. In Rami bar Ḥama’s explanation, plucking a fig effects acquisition by the very act attracting the graver liability. Compare an otherwise chargeable sale without that coincidence. -/
namespace Talmud.ThreePairsAndOneActOfSale
open Catalog

def paragraph1 : List String := ["חלפתא", "אמר", "לו"]
def paragraph10 : List String := ["גנב", "ומכר", "בשבת", "[וכו']:", "והתניא", "פטור"]

def words : List String := paragraph1 ++ paragraph10
def context70ap16 : List String := ["דתניא", "אמר", "רבי", "יוסי", "כשהלך", "אבא", "חלפתא", "אצל", "ר'", "יוחנן", "בן", "נורי", "ללמוד", "תורה", "ואמרי", "לה", "רבי", "יוחנן", "בן", "נורי", "אצל", "אבא"]
def context70bp1 : List String := ["חלפתא", "אמר", "לו"]
def context70bp3 : List String := ["אמר", "לו", "הרי", "זו", "חזקה", "אמר", "לו", "אף", "אני", "אומר", "כן", "אלא", "שרבי", "עקיבא", "חולק", "בדבר", "שהיה", "רבי", "עקיבא", "אומר", "(דברים", "יט,", "טו)", "דבר", "ולא", "חצי", "דבר"]
def context70bp11 : List String := ["אמר", "רמי", "בר", "חמא", "כי", "תניא", "ההיא", "דפטור", "באומר", "לו", "עקוץ", "(לך)", "תאינה", "מתאינתי", "ותיקני", "לי", "גניבותיך"]
def context70bp2 : List String := ["הרי", "שאכלה", "שנה", "ראשונה", "בפני", "שנים", "שניה", "בפני", "שנים", "שלישית", "בפני", "שנים", "מהו"]
def sufficient (requiresWhole onePair : Bool) := !requiresWhole || onePair
def pay (sale capitalAct : Bool) := sale && !capitalAct
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((context70ap16.drop 1).take 3 = ["אמר", "רבי", "יוסי"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((context70ap16.drop 8).take 4 = ["ר'", "יוחנן", "בן", "נורי"]) else
  if p = «abba-halafta» then decide ((context70bp1.drop 0).take 1 = ["חלפתא"]) else
  if p = «rabbi-akiva» then decide ((context70bp3.drop 12).take 3 = ["שרבי", "עקיבא", "חולק"]) else
  if p = «rami-b-hama» then decide ((context70bp11.drop 0).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  false

theorem threePairs (samePair : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «abba-halafta» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["חלפתא", "אמר", "לו"]) ∧
    (((context70bp2.drop 3).take 9 = ["ראשונה", "בפני", "שנים", "שניה", "בפני", "שנים", "שלישית", "בפני", "שנים"]) ∧ (sufficient false samePair = true ∧ sufficient true samePair = samePair)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases samePair <;> decide

theorem oneAct  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 7).take 2 = ["והתניא", "פטור"]) ∧
    (((context70bp11.drop 12).take 5 = ["תאינה", "מתאינתי", "ותיקני", "לי", "גניבותיך"]) ∧ (pay true false = true ∧ pay true true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreePairsAndOneActOfSale
