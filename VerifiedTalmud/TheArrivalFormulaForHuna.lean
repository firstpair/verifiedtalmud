import VerifiedTalmud.Catalog
/-! 33a:12. The assigned span starts with a two-word temporal formula. Identify the arriving sage separately from the patronymic. The patronymic occupies the entire remainder. No teaching following the arrival is supplied on this page. -/
namespace Talmud.TheArrivalFormulaForHuna
open Catalog

def words : List String := ["כי", "אתא", "רב", "הונא", "בריה", "דרב", "יהושע"]

abbrev arrival := words.take 2
abbrev identification := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 4 = ["כי", "אתא", "רב", "הונא"]) ∧
    (arrival = ["כי","אתא"] ∧ identification.take 2 = ["רב","הונא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 4).take 3 = ["בריה", "דרב", "יהושע"]) ∧
    (identification.drop 2 = ["בריה","דרב","יהושע"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheArrivalFormulaForHuna
