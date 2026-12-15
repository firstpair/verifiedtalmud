import VerifiedTalmud.Catalog
/-! 56a:8–10. He is exempt by human law and liable by the laws of Heaven; flags: he caused the damage directly, the damage was physical contact. Frightening without touching is likewise exempt in court though liable before Heaven: no direct physical act. -/
namespace Talmud.ExemptByManLiableByHeaven
open Catalog

def paragraph8 : List String := ["והאיכא", "הנותן", "סם", "המות", "בפני", "בהמת", "חבירו", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]
def paragraph9 : List String := ["והאיכא", "השולח", "את", "הבערה", "ביד", "חרש", "שוטה", "וקטן", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]
def paragraph10 : List String := ["והאיכא", "המבעית", "את", "חבירו", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev liableInCourt (direct physical : Bool) : Bool := direct && physical

theorem textualCase (a : Bool) :
    ((words.drop 1).take 9 = ["הנותן", "סם", "המות", "בפני", "בהמת", "חבירו", "פטור", "מדיני", "אדם"]) ∧
    (liableInCourt false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 27).take 10 = ["והאיכא", "המבעית", "את", "חבירו", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים"]) ∧
    (liableInCourt true false = false ∧ liableInCourt true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptByManLiableByHeaven
