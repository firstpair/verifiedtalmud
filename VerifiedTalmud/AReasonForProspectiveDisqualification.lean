import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73a:3. Hold intervening purchases fixed. When a pair testifies against each witness separately or the defect is robbery, the original novelty of favoring one pair over another is absent. The loss to purchasers survives both changes. These are predictions of the two explanations of Rava. Rabbi Yirmeya of Difti reports Rav Pappa acting like Rava, while Rav Ashi rules like Abaye. -/
namespace Talmud.AReasonForProspectiveDisqualification
open Catalog

def words : List String := ["להך", "לישנא", "דאמרת", "משום", "חידוש", "ליכא", "להך", "לישנא", "דאמרת", "משום", "פסידא", "דלקוחות", "איכא"]
def context73ap4 : List String := ["אמר", "רבי", "ירמיה", "מדפתי", "עבד", "רב", "פפא", "עובדא", "כוותיה", "דרבא", "רב", "אשי", "אמר", "הלכתא", "כוותיה", "דאביי", "והלכתא", "כוותיה", "דאביי", "ביע\"ל", "קג\"ם:"]
def context73ap2 : List String := ["מאי", "בינייהו", "דאסהידו", "ביה", "תרי", "לחד", "ותרי", "לחד", "אי", "נמי", "דפסלינהו", "בגזלנותא"]


def prospective (protectBuyers separatePairs robbery : Bool) :=
  protectBuyers || !(separatePairs || robbery)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context73ap4.drop 8).take 2 = ["כוותיה", "דרבא"]) else
  if p = «rav-yirmeyah-of-difti» then decide ((context73ap4.drop 0).take 4 = ["אמר", "רבי", "ירמיה", "מדפתי"]) else
  if p = «rav-pappa» then decide ((context73ap4.drop 4).take 3 = ["עבד", "רב", "פפא"]) else
  if p = «rav-ashi» then decide ((context73ap4.drop 10).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «abaye» then decide ((context73ap4.drop 14).take 2 = ["כוותיה", "דאביי"]) else
  false

theorem separation (pairs robbery : Bool) :
    (inPassage «rava» = true ∧
     (context73ap2.drop 2).take 6 = ["דאסהידו", "ביה", "תרי", "לחד", "ותרי", "לחד"] ∧
     (context73ap2.drop 10).take 2 = ["דפסלינהו", "בגזלנותא"] ∧
     (words.drop 0).take 6 = ["להך", "לישנא", "דאמרת", "משום", "חידוש", "ליכא"]) ∧
    (prospective false pairs robbery = false ↔ pairs = true ∨ robbery = true) := by
  refine ⟨by decide, ?_⟩
  cases pairs <;> cases robbery <;> decide

theorem buyers (pairs robbery : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 7 = ["להך", "לישנא", "דאמרת", "משום", "פסידא", "דלקוחות", "איכא"]) ∧
    ((prospective true pairs robbery ≠ prospective false pairs robbery ↔ pairs = true ∨ robbery = true) ∧ prospective true false false = prospective false false false) := by
  refine ⟨by decide, ?_⟩
  cases pairs <;> cases robbery <;> decide

end Talmud.AReasonForProspectiveDisqualification
