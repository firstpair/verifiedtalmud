import VerifiedTalmud.Catalog
/-! 56a:18–20. The second flag marks the use of an epithet in place of the explicit name. He is liable either way. -/
namespace Talmud.BlessingByEpithet
open Catalog

def paragraph18 : List String := ["וחכמים", "אומרים", "על", "שם", "המיוחד", "במיתה", "ועל", "הכינויין", "באזהרה"]
def paragraph19 : List String := ["ופליגא", "דרבי", "מיישא", "דאמר", "רבי", "מיישא", "בן", "נח", "שבירך", "את", "השם", "בכינויים", "לרבנן", "חייב"]
def paragraph20 : List String := ["מאי", "טעמא", "דאמר", "קרא", "(ויקרא", "כד,", "טז)", "כגר", "כאזרח", "גר", "ואזרח", "הוא", "דבעינן", "בנקבו", "שם", "אבל", "עובד", "כוכבים", "אפילו", "בכינוי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev death (noahide byEpithet : Bool) := noahide || !byEpithet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meyasha» then decide ((words.drop 11).take 1 = ["מיישא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-meyasha» = true ∧
     (words.drop 2).take 7 = ["על", "שם", "המיוחד", "במיתה", "ועל", "הכינויין", "באזהרה"]) ∧
    (death false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meyasha» = true ∧
     (words.drop 15).take 8 = ["בן", "נח", "שבירך", "את", "השם", "בכינויים", "לרבנן", "חייב"]) ∧
    (death true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BlessingByEpithet
