import VerifiedTalmud.Catalog
/-! 55a:3–5. “From any impurity” includes every impurity that separates from the dead. The flags mark moist and dry flesh; either is impure. Reish Lakish is written ר"ל. A corpse so dry that it crumbles: impure for Reish Lakish (“from any”), pure for Rabbi Yoḥanan, who compares the corpse to a bone (55a:4). -/
namespace Talmud.MoistOrDryCorpseFlesh
open Catalog

def paragraph3 : List String := ["ובשר", "המת", "מנלן", "אמר", "ר\"ל", "אמר", "קרא", "(ויקרא", "כב,", "ה)", "לכל", "טומאתו", "לכל", "טומאות", "הפורשות", "ממנו"]
def paragraph4 : List String := ["רבי", "יוחנן", "אמר", "(במדבר", "יט,", "טז)", "או", "בעצם", "אדם", "או", "בקבר", "אדם", "דומיא", "דעצם", "מה", "עצם", "יבש", "אף", "כאן", "יבש"]
def paragraph5 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאפריך", "אפרוכי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev impureByAny (moist dry : Bool) : Bool := moist || dry
abbrev crumbledImpure (p : Person) : Bool := if p = «rabbi-shimon-b-lakish» then true else if p = «rabbi-yochanan-b-napacha» then false else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["אמר", "ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 3 = ["רבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (m d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 6 = ["לכל", "טומאתו", "לכל", "טומאות", "הפורשות", "ממנו"]) ∧
    (impureByAny m d = true ↔ (m = true ∨ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 4 = ["איכא", "בינייהו", "דאפריך", "אפרוכי"]) ∧
    (crumbledImpure «rabbi-shimon-b-lakish» = true ∧ crumbledImpure «rabbi-yochanan-b-napacha» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoistOrDryCorpseFlesh
