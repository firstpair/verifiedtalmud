import VerifiedTalmud.Catalog
/-! 42b:11–12. The flags mark the court’s verdict and the payment. The Gemara objects that if “shall give” deferred the right, the master of a gored slave would gain the thirty shekels only when they are paid. The flags mark “shall give” and “and he denied”. If the source were giving, the verse should use “and he gave”, not “and he denied”. -/
namespace Talmud.BondFixedAtTheVerdict
open Catalog

def paragraph11 : List String := ["אלא", "מעתה", "גבי", "עבד", "דכתיב", "(שמות", "כא,", "לב)", "כסף", "שלשים", "שקלים", "יתן", "לאדוניו", "הכי", "נמי", "לא", "זיכתה", "תורה", "לאדון", "אלא", "משעת", "נתינה", "יתן", "לחוד", "ונתן", "לחוד"]
def paragraph12 : List String := ["אי", "הכי", "ת\"ל", "וכחש", "ת\"ל", "ונתן", "מיבעי", "ליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev ownerAcquires (verdict paid : Bool) : Bool := verdict || paid
abbrev sourceVerse (shallGive denied : Bool) : Bool := shallGive && !denied

theorem textualCase (v : Bool) :
    ((words.drop 13).take 9 = ["הכי", "נמי", "לא", "זיכתה", "תורה", "לאדון", "אלא", "משעת", "נתינה"]) ∧
    (ownerAcquires v true = true ∧ ownerAcquires false false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    ((words.drop 30).take 4 = ["ת\"ל", "ונתן", "מיבעי", "ליה"]) ∧
    (sourceVerse true false = true ∧ sourceVerse s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BondFixedAtTheVerdict
