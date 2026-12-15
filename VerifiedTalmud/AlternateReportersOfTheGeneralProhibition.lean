import VerifiedTalmud.Catalog
/-! 63a:24–25. Preserve the parenthesized attribution and identify the cited closing words. The alternative attribution precedes a single conclusion denying lashes on the basis of this general prohibition. -/
namespace Talmud.AlternateReportersOfTheGeneralProhibition
open Catalog

def paragraph24 : List String := ["(אמר", "רבי", "יוחנן)", "אזהרה", "לבן", "סורר", "ומורה", "מנין", "ת\"ל", "לא", "תאכלו", "על", "הדם"]
def paragraph25 : List String := ["וא\"ר", "אבין", "בר", "חייא", "ואיתימא", "ר'", "אבין", "בר", "כהנא", "על", "כולם", "אינו", "לוקה", "משום", "דהוה", "ליה", "לאו", "שבכללות"]

def words : List String := paragraph24 ++ paragraph25
abbrev citation := paragraph24.drop 9
abbrev conclusion := paragraph25.drop 9

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן)"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 13).take 4 = ["וא\"ר", "אבין", "בר", "חייא"]) else
  if p = «rebbi-abbin-b-cahana» then decide ((words.drop 18).take 4 = ["ר'", "אבין", "בר", "כהנא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 3).take 5 = ["אזהרה", "לבן", "סורר", "ומורה", "מנין"] ∧
     (words.drop 9).take 4 = ["לא", "תאכלו", "על", "הדם"]) ∧
    (citation = ["לא","תאכלו","על","הדם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rebbi-abbin-b-cahana» = true ∧
     (words.drop 13).take 9 = ["וא\"ר", "אבין", "בר", "חייא", "ואיתימא", "ר'", "אבין", "בר", "כהנא"] ∧
     (words.drop 22).take 9 = ["על", "כולם", "אינו", "לוקה", "משום", "דהוה", "ליה", "לאו", "שבכללות"]) ∧
    (paragraph25[4]? = some "ואיתימא" ∧ conclusion.take 4 = ["על","כולם","אינו","לוקה"] ∧ conclusion.drop 7 = ["לאו","שבכללות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlternateReportersOfTheGeneralProhibition
