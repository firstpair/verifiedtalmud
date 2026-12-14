import VerifiedTalmud.Catalog
/-! 5a:14. A true flag means the rite was performed in the form the verse prescribes. Rav Pappa sets the leper’s rite apart because of this wording. No rule for other rites is inferred. -/
namespace Talmud.LeperLawsAsWritten
open Catalog

def words : List String := ["אמר", "רב", "פפא", "שאני", "הלכות", "מצורע", "דכתיבא", "בהו", "הוייה", "דאמר", "הכתוב", "(ויקרא", "יד,", "ב)", "זאת", "תהיה", "תורת", "המצורע", "תהיה", "בהוייתה", "תהא"]

abbrev valid (asWritten : Bool) := asWritten

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 3 = ["תהיה", "בהוייתה", "תהא"]) ∧
    (valid w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 6 = ["שאני", "הלכות", "מצורע", "דכתיבא", "בהו", "הוייה"]) ∧
    (valid a = valid b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LeperLawsAsWritten
