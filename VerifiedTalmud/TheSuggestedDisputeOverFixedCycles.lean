import VerifiedTalmud.Catalog
/-! 16a:9. At 16a:8 Rav accepts the later result and Shmuel retains the presumption. A true output denotes impurity. The proposed explanation concerns the authority of the rule. Rabbi Zeira at 16a:10 allows a common Torah basis. Only an examination within the interval is conclusive in this alternative. Compare Rav’s timely case with Shmuel’s late case. -/
namespace Talmud.TheSuggestedDisputeOverFixedCycles
open Catalog

def words : List String := ["לימא", "בוסתות", "קמיפלגי", "דמ\"ס", "דאורייתא", "ומ\"ס", "דרבנן"]

def context16ap8 : List String := ["איתמר", "אשה", "שיש", "לה", "וסת", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "ולבסוף", "בדקה", "אמר", "רב", "בדקה", "ומצאת", "טמאה", "טמאה", "טהורה", "טהורה", "ושמואל", "אמר", "אפילו", "בדקה", "ומצאת", "טהורה", "נמי", "טמאה", "מפני", "שאורח", "בזמנו", "בא"]
def context16ap10 : List String := ["אמר", "ר'", "זירא", "דכ\"ע", "וסתות", "דאורייתא", "כאן", "שבדקה", "עצמה", "כשיעור", "וסת", "כאן", "שלא", "בדקה", "עצמה", "כשיעור", "וסת"]
abbrev strict2013 (clean conclusive : Bool) := !clean || !conclusive
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context16ap8.drop 13).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context16ap8.drop 20).take 1 = ["ושמואל"]) else
  if p = «rav-zera» then decide ((context16ap10.drop 1).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 3 = ["לימא", "בוסתות", "קמיפלגי"]) ∧
    (strict2013 c true ≠ strict2013 c false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c x y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 3).take 4 = ["דמ\"ס", "דאורייתא", "ומ\"ס", "דרבנן"]) ∧
    ((!strict2013 c x && strict2013 c y) = true ↔ c = true ∧ x = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases x <;> cases y <;> decide

end Talmud.TheSuggestedDisputeOverFixedCycles
