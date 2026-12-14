import VerifiedTalmud.Catalog
/-! 38a:7. Born on the seventh of Adar and dying on the same day, he completed one hundred and twenty years. The Holy One completes the years of the righteous day for day: dying on the birth date leaves the years whole. -/
namespace Talmud.MosesBornAndDiedOnTheSeventhOfAdar
open Catalog

def words : List String := ["ומנין", "שבשבעה", "באדר", "נולד", "משה", "שנאמר", "(דברים", "לא,", "ב)", "ויאמר", "אליהם", "בן", "מאה", "ועשרים", "שנה", "אנכי", "היום", "לא", "אוכל", "עוד", "לצאת", "ולבא", "שאין", "ת\"ל", "היום", "מה", "ת\"ל", "היום", "מלמד", "שהקב\"ה", "יושב", "וממלא", "שנותיהם", "של", "צדיקים", "מיום", "ליום", "ומחדש", "לחדש", "שנאמר", "(שמות", "כג,", "כו)", "את", "מספר", "ימיך", "אמלא"]

abbrev fullYears (birthDay deathDay years : Nat) : Nat := if birthDay = deathDay then years else years - 1

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 3).take 3 = ["נולד", "משה", "שנאמר"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 1).take 4 = ["שבשבעה", "באדר", "נולד", "משה"]) ∧
    (fullYears 7 7 120 = 120) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d y : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 11).take 6 = ["בן", "מאה", "ועשרים", "שנה", "אנכי", "היום"]) ∧
    (fullYears d d y = y) := by
  refine ⟨by decide, ?_⟩
  simp [fullYears]

end Talmud.MosesBornAndDiedOnTheSeventhOfAdar
