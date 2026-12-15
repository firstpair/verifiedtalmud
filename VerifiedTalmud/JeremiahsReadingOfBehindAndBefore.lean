import VerifiedTalmud.Catalog
/-! 61a:5. Represent the two faces in the reported interpretation as distinct positions on one creation. Project the bearer of each position. Both entries name the same Adam. -/
namespace Talmud.JeremiahsReadingOfBehindAndBefore
open Catalog

def words : List String := ["אי", "נמי", "כדר'", "ירמיה", "בן", "אלעזר", "דאמר", "ר'", "ירמיה", "בן", "אלעזר", "דו", "פרצופין", "ברא", "הקב\"ה", "באדם", "הראשון", "שנאמר", "(תהלים", "קלט,", "ה)", "אחור", "וקדם", "צרתני:"]

inductive Aspect where | behind | before deriving DecidableEq
abbrev formation := [(«adam», Aspect.behind), («adam», Aspect.before)]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 3).take 3 = ["ירמיה", "בן", "אלעזר"]) else
  if p = «adam» then decide ((words.drop 15).take 2 = ["באדם", "הראשון"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     inPassage «adam» = true ∧
     (words.drop 11).take 6 = ["דו", "פרצופין", "ברא", "הקב\"ה", "באדם", "הראשון"]) ∧
    (formation.map Prod.snd = [.behind,.before] ∧ formation.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     inPassage «adam» = true ∧
     (words.drop 21).take 3 = ["אחור", "וקדם", "צרתני:"]) ∧
    (formation.map Prod.fst = [«adam»,«adam»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JeremiahsReadingOfBehindAndBefore
