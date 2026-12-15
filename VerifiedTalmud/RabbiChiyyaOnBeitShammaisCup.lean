import VerifiedTalmud.Catalog
/-! 52a:12. He blesses the wine and drinks it, then recites Grace after Meals; so there are two tannaim reporting Beit Shammai. The flags mark Beit Shammai’s view and a single cup. Rabbi Ḥiyya; anyone the model marks as its teacher is he. -/
namespace Talmud.RabbiChiyyaOnBeitShammaisCup
open Catalog

def words : List String := ["והא", "תני", "רבי", "חייא", "ב\"ש", "אומרים", "מברך", "על", "היין", "ושותהו", "ואחר", "כך", "מברך", "ברכת", "המזון", "אלא", "תרי", "תנאי", "ואליבא", "דב\"ש:"]

abbrev wineThenGrace (shammaiView oneCup : Bool) : Bool := shammaiView && oneCup
abbrev taughtBy (p : Person) : Bool := decide (p = «rabbi-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 3 = ["תני", "רבי", "חייא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 6).take 4 = ["מברך", "על", "היין", "ושותהו"]) ∧
    (wineThenGrace true true = true ∧ wineThenGrace false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 4 = ["והא", "תני", "רבי", "חייא"]) ∧
    (∀ p : Person, taughtBy p = true → p = «rabbi-chiyya») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RabbiChiyyaOnBeitShammaisCup
