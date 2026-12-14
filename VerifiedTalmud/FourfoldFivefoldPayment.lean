import VerifiedTalmud.Catalog
/-! 67b:18. Let p be the value of the animal. The fourfold and fivefold payments are read as including the principal. Compare the multiples only. Rabbi Akiva’s reason applies to both. -/
namespace Talmud.FourfoldFivefoldPayment
open Catalog

def words : List String := ["אמר", "רב", "ששת", "אמינא", "כי", "ניים", "ושכיב", "רב", "אמר", "להא", "שמעתא", "דתניא", "אמר", "ר'", "עקיבא", "מפני", "מה", "אמרה", "תורה", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "מפני", "שנשתרש", "בחטא", "אימת", "אילימא", "לפני", "יאוש"]

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «rav» then decide ((words.drop 6).take 2 = ["ושכיב", "רב"]) else
  if p = «rabbi-akiva» then decide ((words.drop 14).take 1 = ["עקיבא"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 4 = ["משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (p + 3*p = 4*p ∧ p + 4*p = 5*p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f v : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 3 = ["מפני", "שנשתרש", "בחטא"]) ∧
    (f = 4 → v = 5 → v - f = 1 ∧ f + v = 9) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourfoldFivefoldPayment
