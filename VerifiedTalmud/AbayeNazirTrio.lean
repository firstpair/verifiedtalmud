import VerifiedTalmud.Catalog
/-! 10a:8–9. Decode Abaye’s full list and the shorter recapitulation before the last source is quoted. -/
namespace Talmud.AbayeNazirTrio
open Catalog

def words : List String := ["אמר", "אביי", "שמעון", "הצדיק", "ורבי", "שמעון", "ורבי", "אלעזר", "הקפר", "כולן", "שיטה", "אחת", "הן", "דנזיר", "חוטא", "הוי", "שמעון", "הצדיק", "ורבי", "שמעון", "הא", "דאמרן"]

def readName (x y : String) : Option Person :=
  if (x,y) = ("שמעון","הצדיק") then some «shimon-hatzaddik» else
  if (x,y) = ("ורבי","שמעון") then some «shimon-bar-yochai» else
  if (x,y) = ("אלעזר","הקפר") then some «rabbi-elazar-hakappar» else none
def roster (report : Person) (offsets : List Nat) :=
  if report = «abaye» then offsets.filterMap (fun i => readName (words[i]?.getD "") (words[i+1]?.getD "")) else []
theorem full : roster «abaye» [2,4,7] = [«shimon-hatzaddik»,«shimon-bar-yochai»,«rabbi-elazar-hakappar»] ∧ roster «abaye» [16,18] = [«shimon-hatzaddik»,«shimon-bar-yochai»] := by decide
theorem outstanding (p : Person) :
    (p ∈ roster «abaye» [2,4,7] ∧ p ∉ roster «abaye» [16,18]) ↔ p = «rabbi-elazar-hakappar» := by
  rw [full.1,full.2]
  have h : «rabbi-elazar-hakappar» ≠ «shimon-hatzaddik» := by decide
  have i : «rabbi-elazar-hakappar» ≠ «shimon-bar-yochai» := by decide
  simp only [List.mem_cons,List.not_mem_nil]
  grind

end Talmud.AbayeNazirTrio
