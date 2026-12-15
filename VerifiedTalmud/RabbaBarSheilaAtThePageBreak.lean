import VerifiedTalmud.Catalog
/-! 81a:10. The question formula precedes Rabba bar Rav Sheila, including the title within the patronymic. Only the prefixed title remains. Hisda appears on 81b, so this fragment does not identify the addressee as Rav. -/
namespace Talmud.RabbaBarSheilaAtThePageBreak
open Catalog

def words : List String := ["בעא", "מיניה", "רבה", "בר", "רב", "שילא", "מרב"]

abbrev questioner := (words.drop 2).take 4
abbrev trailingTitle := words.drop 6
abbrev afterFormula := words.drop 2

def inPassage (p : Person) : Bool :=
  if p = «rabba-bar-sheila» then decide ((words.drop 2).take 4 = ["רבה", "בר", "רב", "שילא"]) else
  false

theorem textualCase  :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 0).take 6 = ["בעא", "מיניה", "רבה", "בר", "רב", "שילא"]) ∧
    (questioner = ["רבה","בר","רב","שילא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabba-bar-sheila» = true ∧
     (words.drop 5).take 2 = ["שילא", "מרב"]) ∧
    (trailingTitle = ["מרב"] ∧ questioner ++ trailingTitle = afterFormula) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaBarSheilaAtThePageBreak
