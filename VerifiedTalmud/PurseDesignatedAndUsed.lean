import VerifiedTalmud.Catalog
/-! 48b:3–4. The flags record designation for tefillin and actual use for them, as in Rav Ḥisda’s ruling. The second teaching concerns a case ordered from a craftsman. Designation is given, so use decides. -/
namespace Talmud.PurseDesignatedAndUsed
open Catalog

def paragraph3 : List String := ["ת\"ש", "כיס", "שעשאו", "להניח", "בו", "תפילין", "אסור", "להניח", "בו", "מעות", "הניח", "בו", "תפילין", "יניח", "בו", "מעות", "אימא", "עשאו", "והניח", "בו", "תפילין", "אסור", "להניח", "בו", "מעות", "כדרב", "חסדא"]
def paragraph4 : List String := ["ת\"ש", "אמר", "לאומן", "עשה", "לי", "תיק", "של", "ספר", "או", "נרתיק", "של", "תפילין", "עד", "שלא", "נשתמש", "בהן", "קודש", "מותר", "להשתמש", "בהן", "חול", "נשתמש", "בהן", "קודש", "אסור", "להשתמש", "בהן", "חול"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbidden (made used : Bool) := made && used

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 25).take 2 = ["כדרב", "חסדא"]) else
  false

theorem textualCase (m u : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 9 = ["אימא", "עשאו", "והניח", "בו", "תפילין", "אסור", "להניח", "בו", "מעות"]) ∧
    (forbidden m u = true ↔ m = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 39).take 16 = ["עד", "שלא", "נשתמש", "בהן", "קודש", "מותר", "להשתמש", "בהן", "חול", "נשתמש", "בהן", "קודש", "אסור", "להשתמש", "בהן", "חול"]) ∧
    (forbidden true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.PurseDesignatedAndUsed
