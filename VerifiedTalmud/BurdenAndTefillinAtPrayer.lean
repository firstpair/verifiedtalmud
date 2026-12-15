import VerifiedTalmud.Catalog
/-! 105b:6–8. The input is the burden in kav. Under four kav he slings it behind him and prays; at four kav he sets it on the ground first. The first flag marks the arm, the place of tefillin, the second the waist. He may not tie them at his waist, since that treats them with contempt, but he may tie them on his arm. -/
namespace Talmud.BurdenAndTefillinAtPrayer
open Catalog

def paragraph6 : List String := ["לתפלה", "מאי", "היא", "דתניא", "הנושא", "משאוי", "על", "כתיפו", "והגיע", "זמן", "תפלה", "פחות", "מד'", "קבין", "מפשילין", "לאחוריו", "ומתפלל", "ארבעה", "קבין", "מניח", "ע\"ג", "קרקע", "ומתפלל"]
def paragraph7 : List String := ["לתפילין", "מאי", "היא", "דתניא", "היה", "נושא", "משאוי", "על", "ראשו", "ותפילין", "בראשו", "אם", "היו", "תפילין", "רוצצות", "אסור", "ואם", "לאו", "מותר", "באיזו", "משאוי", "אמרו", "במשאוי", "של", "ארבעת", "קבין"]
def paragraph8 : List String := ["תני", "רבי", "חייא", "המוציא", "זבל", "על", "ראשו", "ותפילין", "בראשו", "ה\"ז", "לא", "יסלקם", "לצדדין", "ולא", "יקשרם", "במתניו", "מפני", "שהוא", "נוהג", "בהן", "מנהג", "בזיון", "אבל", "קושרם", "על", "זרועו", "במקום", "תפילין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev prayWithBurden (kav : Nat) : Bool := decide (kav < 4)
abbrev mayTie (onArm atWaist : Bool) : Bool := onArm && !atWaist

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 49).take 3 = ["תני", "רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 3 = ["מפשילין", "לאחוריו", "ומתפלל"]) ∧
    (prayWithBurden 3 = true ∧ prayWithBurden 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 71).take 6 = ["אבל", "קושרם", "על", "זרועו", "במקום", "תפילין"]) ∧
    (mayTie a true = false ∧ mayTie true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BurdenAndTefillinAtPrayer
