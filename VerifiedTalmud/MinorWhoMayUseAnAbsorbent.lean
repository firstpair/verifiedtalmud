import VerifiedTalmud.Catalog
/-! 45a:13–14. From eleven years and a day until twelve years and a day; younger or older she proceeds normally. Age counts completed years beyond the extra day; the flag is Rabbi Meir’s view. Both proceed in the usual way, and Heaven will have mercy. -/
namespace Talmud.MinorWhoMayUseAnAbsorbent
open Catalog

def paragraph13 : List String := ["ואיזוהי", "קטנה", "מבת", "י\"א", "שנה", "ויום", "אחד", "ועד", "י\"ב", "שנה", "ויום", "אחד", "פחות", "מכאן", "או", "יתר", "על", "כן", "משמשת", "והולכת", "דברי", "ר\"מ"]
def paragraph14 : List String := ["וחכ\"א", "אחת", "זו", "ואחת", "זו", "משמשת", "כדרכה", "והולכת", "ומן", "השמים", "ירחמו", "שנאמר", "(תהלים", "קטז,", "ו)", "שומר", "פתאים", "ה'"]

def words : List String := paragraph13 ++ paragraph14
abbrev mustUseCloth (age : Nat) (meirView : Bool) : Bool := meirView && 11 ≤ age && age < 12

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 22 = ["ואיזוהי", "קטנה", "מבת", "י\"א", "שנה", "ויום", "אחד", "ועד", "י\"ב", "שנה", "ויום", "אחד", "פחות", "מכאן", "או", "יתר", "על", "כן", "משמשת", "והולכת", "דברי", "ר\"מ"]) ∧
    (mustUseCloth 11 m = m ∧ mustUseCloth 10 m = false ∧ mustUseCloth 12 m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 8 = ["וחכ\"א", "אחת", "זו", "ואחת", "זו", "משמשת", "כדרכה", "והולכת"]) ∧
    (mustUseCloth a false = false) := by
  refine ⟨by decide, ?_⟩
  simp [mustUseCloth]

end Talmud.MinorWhoMayUseAnAbsorbent
