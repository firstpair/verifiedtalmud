import VerifiedTalmud.Catalog
/-! 67b:2–4. Area counts beit se’a; three stands for more than two. An enclosure of two beit se’a belonging to a gentile prohibits; a larger one does not. For a Jew the rule reverses: two beit se’a does not prohibit, more than two does. -/
namespace Talmud.EnclosureOfTwoBeitSea
open Catalog

def paragraph2 : List String := ["רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "נכרי", "בית", "סאתים", "אוסר", "יותר", "מבית", "סאתים", "אינו", "אוסר"]
def paragraph3 : List String := ["וישראל", "בית", "סאתים", "אינו", "אוסר"]
def paragraph4 : List String := ["יותר", "מבית", "סאתים", "אוסר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev forbids (gentile : Bool) (area : Nat) : Bool := if gentile then area ≤ 2 else 2 < area

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 4 = ["נכרי", "בית", "סאתים", "אוסר"]) ∧
    (forbids true 2 = true ∧ forbids true 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 4 = ["יותר", "מבית", "סאתים", "אוסר"]) ∧
    (forbids false 2 = false ∧ forbids false 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnclosureOfTwoBeitSea
