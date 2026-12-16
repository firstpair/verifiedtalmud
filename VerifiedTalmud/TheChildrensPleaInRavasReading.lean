import VerifiedTalmud.Catalog
/-! 49a:1. Rava introduces this interpretation at the end of 48b. Represent the plea against exacting punishment twice for the same wrongdoing. Given its premise of an earlier loss, the argument rules out a further judgment. The children reason from the proposed future punishment back to the earlier suffering. These two formulations of their objection are equivalent. This is an account of the argument in the passage. -/
namespace Talmud.TheChildrensPleaInRavasReading
open Catalog

def words : List String := ["שמבזבזין", "דין", "אביהם", "לעתיד", "לבוא", "אומרים", "לפניו", "רבונו", "של", "עולם", "מאחר", "שאתה", "עתיד", "ליפרע", "מהן", "למה", "הקהיתה", "שיניהם", "בם"]

abbrev plea907 (earlier later : Prop) := ¬ (earlier ∧ later)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["שמבזבזין", "דין", "אביהם"]) else
  false

theorem textualCase (earlier later : Prop) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["שמבזבזין", "דין", "אביהם", "לעתיד", "לבוא"]) ∧
    (plea907 earlier later → earlier → ¬ later) := by
  refine ⟨by decide, ?_⟩
  exact fun h e l => h ⟨e,l⟩

theorem consequence (earlier later : Prop) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 9 = ["מאחר", "שאתה", "עתיד", "ליפרע", "מהן", "למה", "הקהיתה", "שיניהם", "בם"]) ∧
    ((earlier → ¬ later) ↔ (later → ¬ earlier)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h l e => h e l, fun h e l => h l e⟩

end Talmud.TheChildrensPleaInRavasReading
