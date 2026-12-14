import VerifiedTalmud.Catalog
/-! 43a:2–3. The Mishnah gives two remaining teeth as impure and one as pure. The Mishnah goes on to give three teeth together as impure for wool. Compare with the two of the flax comb. -/
namespace Talmud.CombTeethLeft
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "והא", "תנן", "מסרק", "של", "פשתן", "שניטלו", "שיניו", "ונשתיירו", "בו", "שתים", "טמאות", "ואחת", "טהורה", "וכולן", "שניטלו", "אחת", "אחת", "בפני", "עצמן", "טמאות"]
def paragraph3 : List String := ["של", "צמר", "שניטלו", "שיניו", "אחת", "מבינתים", "טהור", "נשתיירו", "בו", "ג'", "במקום", "אחד", "טמא", "היתה", "החיצונה", "אחת", "מהן", "טהור", "ניטלו", "ב'", "ועשאן", "למלקט", "טמאות", "אחת", "והתקינה", "לנר", "או", "למיתוח", "טמאה"]

def words : List String := paragraph2 ++ paragraph3


theorem textualCase (i q : Nat) :
    ((words.drop 9).take 6 = ["ונשתיירו", "בו", "שתים", "טמאות", "ואחת", "טהורה"]) ∧
    (i = 2 → q = 1 → i = q + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t f : Nat) :
    ((words.drop 22).take 7 = ["של", "צמר", "שניטלו", "שיניו", "אחת", "מבינתים", "טהור"]) ∧
    (t = 3 → f = 2 → t = f + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CombTeethLeft
