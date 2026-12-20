import VerifiedTalmud.Catalog
/-! 44b:1–2, 44b:3. Use due and exempt as the only two possible statuses. Both directions of improper cross-designation disappear if the two obligations are the same, even where that status is uncertain. For the former owner harvesting his own vineyard, group the four listed gifts together. The baraita preserves them while exempting from tithe. In the reply to the challenge to Reish Lakish, as in Ulla’s account here, the Rabbis supply the exemption. -/
namespace Talmud.TithingFromTheSameField
open Catalog

def paragraph1 : List String := ["ודלמא", "אתי", "לעשורי", "מן", "החיוב", "על", "הפטור", "ומן", "הפטור", "על", "החיוב"]
def paragraph2 : List String := ["דאמרי'", "ליה", "כי", "מעשרת", "עשר", "מיניה", "וביה"]
def paragraph3 : List String := ["מיתיבי", "המפקיר", "את", "כרמו", "ולשחר", "עמד", "ובצרו", "חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפיאה", "ופטור", "מן", "המעשר"]
def context44bp4 : List String := ["בשלמא", "לעולא", "דרבנן", "קתני", "לה", "ודאורייתא", "קתני", "לה", "אלא", "לריש", "לקיש", "אמאי", "פטור", "מן", "המעשר"]
def context44bp5 : List String := ["אמר", "לך", "כי", "אמרי", "אנא", "לר'", "יוסי", "הא", "רבנן", "היא"]
def context44ap5 : List String := ["אבל", "דאורייתא", "לא", "הוי", "הפקר"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def safePair (sourceDue targetDue : Bool) := sourceDue == targetDue
def harvest (ownerHarvested exemptFromTithe : Bool) := (ownerHarvested,!exemptFromTithe)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context44bp4.drop 1).take 1 = ["לעולא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context44bp4.drop 9).take 2 = ["לריש", "לקיש"]) else
  false

theorem avoidMismatch (a b : Bool) :
    ((context44ap5.drop 0).take 5 = ["אבל", "דאורייתא", "לא", "הוי", "הפקר"] ∧
     (words.drop 3).take 8 = ["מן", "החיוב", "על", "הפטור", "ומן", "הפטור", "על", "החיוב"] ∧
     (words.drop 15).take 3 = ["עשר", "מיניה", "וביה"]) ∧
    (safePair a a = true ∧ safePair a b = safePair b a ∧ (safePair a b = false ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem vineyard (x : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context44bp5.drop 7).take 3 = ["הא", "רבנן", "היא"] ∧
     (words.drop 25).take 8 = ["חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפיאה", "ופטור", "מן", "המעשר"]) ∧
    ((harvest true x).1 = true ∧ ((harvest true x).2 = false ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TithingFromTheSameField
