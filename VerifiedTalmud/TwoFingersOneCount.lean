import VerifiedTalmud.Catalog
/-! 23a:7. Keep Rav Ḥisda’s allowance for the sick separate from the count. With the third finger accompanying the index, cap the two displayed at one, as in the reply. Model the counted signal itself. The thumb is rejected, unlike the accompanying third finger. The separate disciplinary sanction is outside the count. -/
namespace Talmud.TwoFingersOneCount
open Catalog

def words : List String := ["ואין", "מונין", "לו", "אלא", "אחת", "והתניא", "אין", "מוציאין", "לא", "שליש", "ולא", "גודל", "מפני", "הרמאים", "ואם", "הוציא", "שליש", "מונין", "לו", "גודל", "אין", "מונין", "לו", "ולא", "עוד", "[אלא]", "שלוקה", "מן", "הממונה", "בפקיע"]
def context23ap6 : List String := ["אמר", "רב", "חסדא", "לא", "קשיא", "כאן", "בבריא", "כאן", "בחולה", "והתניא", "אחת", "מוציאין", "שתים", "אין", "מוציאין", "במה", "דברים", "אמורים", "בבריא", "אבל", "בחולה", "אפילו", "שתים", "מוציאין", "והיחידין", "מוציאין", "שתים", "ואין", "מונין", "להן", "אלא", "אחת"]
def context23ap8 : List String := ["מאי", "מונין", "לו", "נמי", "אחת"]


def votes (extra thumb : Bool) : Nat :=
  if thumb then 0 else min 1 (if extra then 2 else 1)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context23ap6.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem twoDisplays (extra : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context23ap6.drop 19).take 5 = ["אבל", "בחולה", "אפילו", "שתים", "מוציאין"] ∧
     (context23ap8.drop 0).take 5 = ["מאי", "מונין", "לו", "נמי", "אחת"] ∧
     (words.drop 0).take 5 = ["ואין", "מונין", "לו", "אלא", "אחת"] ∧
     (words.drop 14).take 5 = ["ואם", "הוציא", "שליש", "מונין", "לו"]) ∧
    (votes extra false = 1 ∧ (votes extra false < (if extra then 2 else 1) ↔ extra = true)) := by
  refine ⟨by decide, ?_⟩
  cases extra <;> decide

theorem thumbExcluded (e thumb : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context23ap8.drop 0).take 5 = ["מאי", "מונין", "לו", "נמי", "אחת"] ∧
     (words.drop 19).take 4 = ["גודל", "אין", "מונין", "לו"]) ∧
    (votes e thumb = 0 ↔ thumb = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases thumb <;> decide

end Talmud.TwoFingersOneCount
