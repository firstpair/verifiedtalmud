import VerifiedTalmud.Catalog
/-! 8b:1–3. Hold the vessel qualified. The ordinary offering here also requires frankincense. The tenth-ephah measure serves the sinner’s flour offering. The log serves the separate purification oil rite. -/
namespace Talmud.HaninasTwoAnointedMeasures
open Catalog

def paragraph1 : List String := ["לא", "זו", "קדושה", "בלא", "זו", "ולא", "זו", "קדושה", "בלא", "זו"]
def paragraph2 : List String := ["ולר'", "חנינא", "עשרון", "למה", "נמשח", "(והלא", "אינו", "עשוי", "אלא", "למדידת", "קמח", "בלבד", "והקמח", "אינו", "קדוש", "בלא", "שמן)", "למנחת", "חוטא"]
def paragraph3 : List String := ["ולוג", "למה", "נמשח", "ללוג", "של", "מצורע"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev ordinary (flour oil incense : Bool) := flour && oil && incense
abbrev completeUse (sinFlour therapeuticOil : Bool) := sinFlour || therapeuticOil

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 2 = ["ולר'", "חנינא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 10 = ["לא", "זו", "קדושה", "בלא", "זו", "ולא", "זו", "קדושה", "בלא", "זו"]) ∧
    (ordinary true false i = false ∧ ordinary false true i = false ∧ ordinary true true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 10).take 5 = ["ולר'", "חנינא", "עשרון", "למה", "נמשח"] ∧
     (words.drop 27).take 2 = ["למנחת", "חוטא"] ∧
     (words.drop 29).take 6 = ["ולוג", "למה", "נמשח", "ללוג", "של", "מצורע"]) ∧
    (completeUse true false = true ∧ completeUse false true = true ∧ completeUse false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninasTwoAnointedMeasures
