import VerifiedTalmud.Catalog
/-! 40a:4–5. The first flag records that the first clause must match the latter. The second records that the first clause follows Shmuel. Once the latter clause is taken as specific to its own reason, the first clause may follow either Rav or Shmuel. -/
namespace Talmud.LatterClauseLikeShmuel
open Catalog

def paragraph4 : List String := ["ורבי", "אלעזר", "לימא", "מדסיפא", "כשמואל", "מתרץ", "רישא", "נמי", "כשמואל", "סבירא", "ליה"]
def paragraph5 : List String := ["לא", "סיפא", "דוקא", "דקתני", "שהכל", "מין", "מטבע", "אחת", "ורישא", "כרב", "או", "כשמואל"]

def words : List String := paragraph4 ++ paragraph5
abbrev firstFollows (forced viewShmuel : Bool) := !forced || viewShmuel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["ורבי", "אלעזר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["כשמואל"]) else
  if p = «rav» then decide ((words.drop 20).take 1 = ["כרב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 6 = ["מדסיפא", "כשמואל", "מתרץ", "רישא", "נמי", "כשמואל"]) ∧
    (firstFollows true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 4 = ["ורישא", "כרב", "או", "כשמואל"]) ∧
    (firstFollows false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.LatterClauseLikeShmuel
