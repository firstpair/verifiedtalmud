import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:4–6. The flags mark agreement with Abaye in principle and concern for buyers whose purchases the witnesses had confirmed. That concern alone stops retroactive disqualification. Rav Pappi ruled in practice like Rava; Mar bar Rav Ashi said the halakha follows Abaye. -/
namespace Talmud.RetroactiveDisqualificationAndBuyers
open Catalog

def paragraph4 : List String := ["איכא", "דאמרי", "רבא", "נמי", "כאביי", "סבירא", "ליה", "ומאי", "טעם", "קאמר", "מכאן", "ולהבא", "משום", "פסידא", "דלקוחות"]
def paragraph5 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאסהידו", "בי", "תרי", "בחד", "אי", "נמי", "דפסלינהו", "בגזלנותא"]
def paragraph6 : List String := ["ואמר", "ר'", "ירמיה", "מדיפתי", "עבד", "רב", "פפי", "עובדא", "כוותיה", "דרבא", "מר", "בר", "רב", "אשי", "אמר", "הלכתא", "כותיה", "דאביי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev retroactive (agreesInPrinciple protectsBuyers : Bool) := agreesInPrinciple && !protectsBuyers
abbrev rulingFollows (judge : Person) : Person := if judge = «rav-pappi» then «rava» else if judge = «mar-b-rav-ashi» then «abaye» else judge

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["רבא", "נמי"]) else
  if p = «abaye» then decide ((words.drop 4).take 2 = ["כאביי", "סבירא"]) else
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 29).take 2 = ["ירמיה", "מדיפתי"]) else
  if p = «rav-pappi» then decide ((words.drop 31).take 3 = ["עבד", "רב", "פפי"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 37).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 10).take 5 = ["מכאן", "ולהבא", "משום", "פסידא", "דלקוחות"]) ∧
    (retroactive true true = false ∧ retroactive true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yirmeyah-of-difti» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 31).take 14 = ["עבד", "רב", "פפי", "עובדא", "כוותיה", "דרבא", "מר", "בר", "רב", "אשי", "אמר", "הלכתא", "כותיה", "דאביי"]) ∧
    (rulingFollows «rav-pappi» = «rava» ∧ rulingFollows «mar-b-rav-ashi» = «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RetroactiveDisqualificationAndBuyers
