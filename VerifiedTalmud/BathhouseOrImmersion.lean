import VerifiedTalmud.Catalog
/-! 55b:21–22. The flags mark a nearby bathhouse and a nearby river fit for immersion. Ulla looks only at the bathhouse. With a river beside the house and no bathhouse, Ulla’s concern remains and Rabbi Yoḥanan’s does not. -/
namespace Talmud.BathhouseOrImmersion
open Catalog

def paragraph21 : List String := ["מאי", "טעמא", "עולא", "אמר", "שאין", "להן", "מרחצאות", "ורבי", "יוחנן", "אמר", "מפני", "שמרגישין", "זה", "לזה", "בטבילה"]
def paragraph22 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "נהרא", "דסמיך", "לביתא"]

def words : List String := paragraph21 ++ paragraph22
abbrev ullaConcern (bathhouseNear riverNear : Bool) := !bathhouseNear
abbrev yohananConcern (bathhouseNear riverNear : Bool) := !riverNear

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 2 = ["עולא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (b r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 3 = ["שאין", "להן", "מרחצאות"] ∧
     (words.drop 10).take 5 = ["מפני", "שמרגישין", "זה", "לזה", "בטבילה"]) ∧
    (ullaConcern b r = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

theorem consequence (b r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 3 = ["נהרא", "דסמיך", "לביתא"]) ∧
    (ullaConcern false true = true ∧ yohananConcern false true = false ∧ (yohananConcern b r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.BathhouseOrImmersion
