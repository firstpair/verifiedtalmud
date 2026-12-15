import VerifiedTalmud.Catalog
/-! 35b:9–10. The first flag marks Rabbi Yohanan’s view (otherwise Reish Lakish’s), the second that the offspring proved not viable. Rabbi Yohanan reasons that had Elijah said the fetus would miscarry she would have been fit for halitza, so the matter is revealed retroactively. The flags are as before. Reish Lakish (written ר"ל) says we do not say the matter is revealed retroactively, so under his view the halitza is not validated whatever the outcome. -/
namespace Talmud.NonViableOffspringRevealedRetroactively
open Catalog

def paragraph9 : List String := ["איבעית", "אימא", "סברא", "רבי", "יוחנן", "סבר", "אם", "יבא", "אליהו", "ויאמר", "דהא", "דאיעברא", "מפולי", "מפלה", "מי", "לאו", "בת", "חליצה", "ויבום", "היא", "השתא", "נמי", "תגלי", "מילתא", "למפרע"]
def paragraph10 : List String := ["ור\"ל", "אמר", "תגלי", "מילתא", "למפרע", "לא", "אמרינן"]

def words : List String := paragraph9 ++ paragraph10
abbrev revealedRetroactively (yohanan nonViable : Bool) := yohanan && nonViable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 25).take 1 = ["ור\"ל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 5 = ["השתא", "נמי", "תגלי", "מילתא", "למפרע"]) ∧
    (revealedRetroactively true true = true ∧ revealedRetroactively true false = false ∧ revealedRetroactively y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 27).take 5 = ["תגלי", "מילתא", "למפרע", "לא", "אמרינן"]) ∧
    (revealedRetroactively false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NonViableOffspringRevealedRetroactively
