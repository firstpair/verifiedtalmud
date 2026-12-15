import VerifiedTalmud.Catalog
/-! 20b:2–3. Model the assignment of clauses only. True denotes the sanctity class and release by ḥalitza respectively. The first action is paired with the mitzva prohibition and the second with sanctity. No permission to perform a prohibited act follows. -/
namespace Talmud.DistributingTheTwoLevirateClauses
open Catalog

def paragraph2 : List String := ["מתיב", "רבא", "איסור", "מצוה", "ואיסור", "קדושה", "בא", "עליה", "או", "חלץ", "לה", "נפטרה", "צרתה", "ואי", "ס\"ד", "חייבי", "לאוין", "מדאורייתא", "לחליצה", "רמיא", "לייבום", "לא", "רמיא", "כי", "בא", "עליה", "אמאי", "נפטרה", "צרתה"]
def paragraph3 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "לצדדין", "קתני", "בא", "עליה", "אאיסור", "מצוה", "חלץ", "לה", "אאיסור", "קדושה"]

def words : List String := paragraph2 ++ paragraph3
abbrev cited (sanctity release : Bool) := sanctity == release

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["מתיב", "רבא", "איסור", "מצוה", "ואיסור", "קדושה"] ∧
     (words.drop 6).take 7 = ["בא", "עליה", "או", "חלץ", "לה", "נפטרה", "צרתה"] ∧
     (words.drop 35).take 2 = ["לצדדין", "קתני"]) ∧
    (cited s true ≠ cited s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 37).take 8 = ["בא", "עליה", "אאיסור", "מצוה", "חלץ", "לה", "אאיסור", "קדושה"]) ∧
    (cited s r = true ↔ (s = false ∧ r = false) ∨ (s = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.DistributingTheTwoLevirateClauses
