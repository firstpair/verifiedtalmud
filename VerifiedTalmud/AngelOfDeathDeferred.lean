import VerifiedTalmud.Catalog
/-! 28a:20–21. The first flag marks that he was eating teruma, called holy, the second that he asked for a delay; the moment passed. Rabbi Elazar is taken as Rabbi Elazar ben Pedat, a priest. Not in the market like an animal but at home. -/
namespace Talmud.AngelOfDeathDeferred
open Catalog

def paragraph20 : List String := ["רבי", "אלעזר", "הוה", "קאכיל", "תרומה", "איתחזי", "ליה", "א\"ל", "תרומה", "קא", "אכילנא", "ולאו", "קודש", "איקרי", "חלפא", "ליה", "שעתא"]
def paragraph21 : List String := ["רב", "ששת", "איתחזי", "ליה", "בשוקא", "אמר", "ליה", "בשוקא", "כבהמה", "איתא", "לגבי", "ביתא"]

def words : List String := paragraph20 ++ paragraph21
abbrev deathDeferred (eatingTeruma asked : Bool) := eatingTeruma && asked
abbrev dignified (atHome inMarket : Bool) := atHome && !inMarket

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["רבי", "אלעזר", "הוה"]) else
  if p = «rav-sheshet» then decide ((words.drop 17).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 8).take 6 = ["תרומה", "קא", "אכילנא", "ולאו", "קודש", "איקרי"]) ∧
    (deathDeferred true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 24).take 5 = ["בשוקא", "כבהמה", "איתא", "לגבי", "ביתא"]) ∧
    (dignified false true = false ∧ dignified true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AngelOfDeathDeferred
