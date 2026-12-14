import VerifiedTalmud.Catalog
/-! 9a:3–4. The flags record that he said “I am” and that a nazirite was passing before him; otherwise he may have meant a fast. When he said “by it, that I will not eat”, rather than that he will eat. -/
namespace Talmud.ApparentVowsAndANaziritePassing
open Catalog

def paragraph3 : List String := ["הריני", "נזירות", "דלמא", "הריני", "בתענית", "קאמר", "אמר", "שמואל", "כשהיה", "נזיר", "עובר", "לפניו"]
def paragraph4 : List String := ["(עלי", "בקרבן)", "הימנו", "בשבועה", "דלמא", "הימנו", "דאכילנא", "קאמר", "אמר", "רבא", "דאמר", "הימנו", "שלא", "אוכל"]

def words : List String := paragraph3 ++ paragraph4
abbrev nazirVow (saysHereby naziritePassing : Bool) := saysHereby && naziritePassing
abbrev oathVow (saysNotEat : Bool) := saysNotEat

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 3 = ["אמר", "שמואל", "כשהיה"]) else
  if p = «rava» then decide ((words.drop 20).take 3 = ["אמר", "רבא", "דאמר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["הריני", "נזירות", "דלמא", "הריני", "בתענית"]) ∧
    (nazirVow true true = true ∧ nazirVow s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["דאמר", "הימנו", "שלא", "אוכל"]) ∧
    (oathVow true = true ∧ (oathVow false = nazirVow false false)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.ApparentVowsAndANaziritePassing
