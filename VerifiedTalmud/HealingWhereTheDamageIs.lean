import VerifiedTalmud.Catalog
/-! 84a:13–15. The flags mark the monetary reading and that the victim needs a doctor. Healing is owed on the monetary reading; on the literal one both would need a doctor. The flag marks the analogy from the ox; the number is the value of the eye. From the ox the payment is money. -/
namespace Talmud.HealingWhereTheDamageIs
open Catalog

def paragraph13 : List String := ["רב", "פפא", "משמיה", "דרבא", "אמר", "אמר", "קרא", "(שמות", "כא,", "יט)", "ורפא", "ירפא", "ליתן", "רפואה", "במקום", "נזק", "ואי", "סלקא", "דעתך", "ממש", "כי", "היכי", "דהאי", "בעי", "אסייא", "האי", "נמי", "בעי", "אסייא"]
def paragraph14 : List String := ["מאי", "קושיא", "דלמא", "איכא", "דסליק", "בשריה", "הייא", "ואיכא", "דלא", "סליק", "בשריה", "הייא", "למאי", "נפקא", "מינה", "למיתב", "ליה", "היאך", "דביני", "ביני"]
def paragraph15 : List String := ["רב", "אשי", "אמר", "אתיא", "תחת", "תחת", "משור", "כתיב", "הכא", "(שמות", "כא,", "כד)", "עין", "תחת", "עין", "וכתיב", "התם", "(שמות", "כא,", "לו)", "שלם", "ישלם", "שור", "תחת", "השור", "מה", "להלן", "ממון", "אף", "כאן", "ממון"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev healingOwed (monetary victimNeedsDoctor : Bool) : Bool := monetary && victimNeedsDoctor
abbrev compensation (fromOx : Bool) (eyeValue : Nat) : Nat := if fromOx then eyeValue else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["רב", "פפא", "משמיה", "דרבא"]) else
  if p = «rava» then decide ((words.drop 2).take 3 = ["משמיה", "דרבא", "אמר"]) else
  if p = «rav-ashi» then decide ((words.drop 49).take 4 = ["רב", "אשי", "אמר", "אתיא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 4 = ["ליתן", "רפואה", "במקום", "נזק"]) ∧
    (healingOwed true true = true ∧ healingOwed false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 69).take 5 = ["שלם", "ישלם", "שור", "תחת", "השור"]) ∧
    (compensation true v = v ∧ compensation false v = 0) := by
  refine ⟨by decide, ?_⟩
  simp [compensation]

end Talmud.HealingWhereTheDamageIs
