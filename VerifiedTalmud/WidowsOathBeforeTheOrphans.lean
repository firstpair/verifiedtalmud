import VerifiedTalmud.Catalog
/-! 35a:6–7. The first flag marks a widow, the second that she collects her marriage contract. Only a widow is spared; a divorcée is made to swear. She labours for the orphans and might permit herself what she has earned; so no oath is imposed on her when she collects. -/
namespace Talmud.WidowsOathBeforeTheOrphans
open Catalog

def paragraph6 : List String := ["אי", "משום", "הא", "מאי", "איריא", "אלמנה", "אפילו", "גרושה", "נמי", "אלמה", "א\"ר", "זירא", "אמר", "שמואל", "לא", "שנו", "אלא", "אלמנה", "אבל", "גרושה", "משביעין", "אותה"]
def paragraph7 : List String := ["אלמנה", "שאני", "דבההיא", "הנאה", "דקא", "טרחה", "קמי", "דיתמי", "אתיא", "לאורויי", "היתרא"]

def words : List String := paragraph6 ++ paragraph7
abbrev oathRequired (widow collects : Bool) := collects && !widow

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 11).take 2 = ["זירא", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 8 = ["לא", "שנו", "אלא", "אלמנה", "אבל", "גרושה", "משביעין", "אותה"]) ∧
    (oathRequired false true = true ∧ oathRequired true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 22).take 2 = ["אלמנה", "שאני"]) ∧
    ((oathRequired w true = true) ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WidowsOathBeforeTheOrphans
