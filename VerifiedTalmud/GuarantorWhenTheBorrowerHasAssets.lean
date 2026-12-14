import VerifiedTalmud.Catalog
/-! 173b:1–6. If he stipulated that he would collect from whomever he wished, he collects from the guarantor even if the borrower has assets. The first flag is the stipulation, the second the borrower’s assets. Rabba and Rav Yosef explain the unstipulated case: the guarantor returns the man he was given. Rabban Shimon ben Gamliel of the Mishna is taken as the second of that name, identification assumed. If the borrower has property, the creditor never collects from the guarantor, with or without the stipulation. Rav Naḥman calls excusing the guarantor a Persian ruling without reason. -/
namespace Talmud.GuarantorWhenTheBorrowerHasAssets
open Catalog

def paragraph1 : List String := ["ואם", "אמר", "לו", "על", "מנת", "שאפרע", "ממי", "שארצה", "יפרע", "מן", "הערב", "רשב\"ג", "אומר", "אם", "יש", "נכסים", "ללוה", "בין", "כך", "ובין", "כך", "לא", "יפרע", "מן", "הערב"]
def paragraph2 : List String := ["וכן", "היה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "הערב", "לאשה", "בכתובתה", "והיה", "בעלה", "מגרשה", "ידירנה", "הנאה", "שמא", "יעשו", "קנוניא", "על", "נכסים", "של", "זה", "ויחזיר", "את", "אשתו:"]
def paragraph3 : List String := ["גמ׳", "מאי", "טעמא", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "גברא", "אשלימת", "לי", "גברא", "אשלימי", "לך"]
def paragraph4 : List String := ["מתקיף", "לה", "רב", "נחמן", "האי", "דינא", "דפרסאי"]
def paragraph5 : List String := ["אדרבה", "בתר", "ערבא", "אזלי"]
def paragraph6 : List String := ["אלא", "בי", "דינא", "דפרסאי", "דלא", "יהבי", "טעמא", "למילתייהו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev firstTannaPays (stipulated borrowerAssets : Bool) : Bool := stipulated || !borrowerAssets
abbrev rsbgPays (stipulated borrowerAssets : Bool) : Bool := !borrowerAssets

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 2 = ["רשב\"ג", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 53).take 3 = ["רבה", "ורב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 54).take 3 = ["ורב", "יוסף", "דאמרי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 64).take 4 = ["מתקיף", "לה", "רב", "נחמן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 8 = ["על", "מנת", "שאפרע", "ממי", "שארצה", "יפרע", "מן", "הערב"]) ∧
    (firstTannaPays true a = true ∧ firstTannaPays false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 12 = ["אם", "יש", "נכסים", "ללוה", "בין", "כך", "ובין", "כך", "לא", "יפרע", "מן", "הערב"]) ∧
    (rsbgPays s true = false ∧ rsbgPays s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GuarantorWhenTheBorrowerHasAssets
