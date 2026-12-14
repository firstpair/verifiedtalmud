import VerifiedTalmud.Catalog
/-! 113b:8–9. Measure in half-parasangs, so the neck of three parasangs is six and the head of one and a half is three. Forty parasangs are eighty half-parasangs. The head measures three half-parasangs, so twenty-six heads fall short and twenty-seven exceed. -/
namespace Talmud.ReemHeadAndArk
open Catalog

def paragraph8 : List String := ["והאמר", "רבה", "בר", "בר", "חנה", "לדידי", "חזי", "לי", "אורזילא", "דרימא", "בת", "יומא", "והוי", "כהר", "תבור", "והר", "תבור", "כמה", "הויא", "ארבעין", "פרסי", "משכא", "דצואריה", "תלתא", "פרסי", "מרבעתא", "דרישא", "פרסא", "ופלגא", "רמא", "כבא", "וסכר", "ירדנא"]
def paragraph9 : List String := ["א\"ר", "יוחנן", "ראשו", "הכניסו", "לתיבה", "והאמר", "מר", "מרבעתא", "דרישא", "פרסא", "ופלגא", "אלא", "ראש", "חוטמו", "הכניסו", "לתיבה"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 34).take 1 = ["יוחנן"]) else
  false

theorem textualCase (neck head : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 8 = ["משכא", "דצואריה", "תלתא", "פרסי", "מרבעתא", "דרישא", "פרסא", "ופלגא"]) ∧
    (neck = 6 → head = 3 → neck = 2*head) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (tabor : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["והר", "תבור", "כמה", "הויא", "ארבעין", "פרסי"]) ∧
    (tabor = 80 → 26*3 < tabor ∧ tabor < 27*3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ReemHeadAndArk
