import VerifiedTalmud.Catalog
/-! 34b:10–11. The first flag marks Rabbi Yoḥanan’s view, the second intent for a later idolatrous rite. He carries the intent from one rite to the next, so the animal is forbidden. Reish Lakish permits the animal whatever the intent for the later rite. -/
namespace Talmud.SlaughterForALaterIdolatrousRite
open Catalog

def paragraph10 : List String := ["דאתמר", "השוחט", "את", "הבהמה", "לזרוק", "דמה", "לעבודת", "כוכבים", "להקטיר", "חלבה", "לעבודת", "כוכבים", "רבי", "יוחנן", "אמר", "אסורה", "קסבר", "מחשבין", "מעבודה", "לעבודה", "וילפינן", "חוץ", "מפנים"]
def paragraph11 : List String := ["ורשב\"ל", "אמר", "מותרת"]

def words : List String := paragraph10 ++ paragraph11
abbrev forbidden (yochananView intendsLaterRite : Bool) : Bool := yochananView && intendsLaterRite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 1 = ["ורשב\"ל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 4 = ["רבי", "יוחנן", "אמר", "אסורה"]) ∧
    (forbidden true true = true ∧ forbidden y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 3 = ["ורשב\"ל", "אמר", "מותרת"]) ∧
    (forbidden false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SlaughterForALaterIdolatrousRite
