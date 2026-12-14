import VerifiedTalmud.Catalog
/-! 22b:7–8. The flags mark mourning for a parent, being rebuked by friends, and thirty days having passed. For other relatives the thirty days decide; for a parent, only his friends’ rebuke. The flags mark a joyous occasion and a gathering of friends. On his reading the thirty days apply to the gathering of friends; a baraita listing joy separately is left as a difficulty. -/
namespace Talmud.HaircutAndJoyAfterThirtyDays
open Catalog

def paragraph7 : List String := ["על", "כל", "המתים", "כולן", "מסתפר", "לאחר", "ל'", "יום", "על", "אביו", "ועל", "אמו", "עד", "שיגערו", "בו", "חבריו", "על", "כל", "המתים", "כולן", "נכנס", "לבית", "השמחה", "לאחר", "ל'", "יום", "על", "אביו", "ועל", "אמו", "לאחר", "י\"ב", "חדש"]
def paragraph8 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "ולשמחת", "מריעות", "מיתיבי", "ולשמחה", "ולמריעות", "ל'", "יום", "קשיא"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayCut (parent rebuked past30 : Bool) : Bool := if parent then rebuked else past30
abbrev thirtyDaysFor (joy friendship : Bool) : Bool := friendship

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 34).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (r p : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 0).take 6 = ["על", "כל", "המתים", "כולן", "מסתפר", "לאחר"]) ∧
    ((mayCut false r p = true ↔ p = true) ∧ (mayCut true r p = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence (j f : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 33).take 7 = ["אמר", "רבה", "בר", "בר", "חנה", "ולשמחת", "מריעות"]) ∧
    (thirtyDaysFor j f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases f <;> decide

end Talmud.HaircutAndJoyAfterThirtyDays
