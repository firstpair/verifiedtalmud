import VerifiedTalmud.Catalog
/-! 95b:6–8. First flag: one advises a sale; second: the sale relies on the ruling of Rabban Shimon ben Gamliel. He who advises selling property under that ruling is cunning; Abaye answers that he spoke of a woman who already married. רשב"ג is the Tanna Rabban Shimon ben Gamliel II of the mishna. Code 0 is the husband, 1 the heir after her, 2 the buyer. The husband takes from the buyer, the heir from the husband, the buyer from the heir; the circle closes, so all the property is left with the buyer. -/
namespace Talmud.CunningAdviceAndTheCircle
open Catalog

def paragraph6 : List String := ["ומי", "אמר", "אביי", "הכי", "והאמר", "אביי", "איזהו", "רשע", "ערום", "זה", "המשיא", "עצה", "למכור", "בנכסים", "כרשב\"ג"]
def paragraph7 : List String := ["מי", "קאמר", "תינשא", "נשאת", "קאמר"]
def paragraph8 : List String := ["ואמר", "אביי", "נכסי", "ליך", "ואחריך", "לפלוני", "ומכרה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות", "ואחריך", "מיד", "בעל", "ולוקח", "מיד", "אחריך", "ומוקמינן", "לכולהו", "בידא", "דלוקח"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev cunning (advisesSale rashbagRule : Bool) : Bool := advisesSale && rashbagRule
abbrev takesFrom (claimant : Nat) : Nat := (claimant + 2) % 3

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 6).take 9 = ["איזהו", "רשע", "ערום", "זה", "המשיא", "עצה", "למכור", "בנכסים", "כרשב\"ג"]) ∧
    (cunning true true = true ∧ cunning false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 38).take 4 = ["ומוקמינן", "לכולהו", "בידא", "דלוקח"]) ∧
    (takesFrom 0 = 2 ∧ takesFrom 1 = 0 ∧ takesFrom 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CunningAdviceAndTheCircle
