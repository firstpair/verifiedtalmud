import VerifiedTalmud.Catalog
/-! 63b:1. The two names occur in parent to child order in the closing words of the list. Joshua is last in the quoted list. The inference about children in the argument on 63a depends on treating the list as exhaustive. -/
namespace Talmud.TheLastTwoNamesOfEphraimsLine
open Catalog

def words : List String := ["וכתיב", "(דברי", "הימים", "א", "ז,", "כז)", "נון", "בנו", "יהושע", "בנו"]

abbrev ending595 := [«nun1», «joshua»]

def inPassage (p : Person) : Bool :=
  if p = «nun1» then decide ((words.drop 6).take 1 = ["נון"]) else
  if p = «joshua» then decide ((words.drop 8).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «nun1» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 6).take 4 = ["נון", "בנו", "יהושע", "בנו"]) ∧
    (ending595[0]? = some «nun1» ∧ ending595[1]? = some «joshua») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «nun1» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 6).take 4 = ["נון", "בנו", "יהושע", "בנו"]) ∧
    (ending595[2]? = none ∧ ending595.getLast? = some «joshua») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLastTwoNamesOfEphraimsLine
