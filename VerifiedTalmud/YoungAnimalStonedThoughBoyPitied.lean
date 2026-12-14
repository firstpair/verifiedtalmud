import VerifiedTalmud.Catalog
/-! 55b:9–12. Rava cites the Mishnah: nine years and one day. Age is given in whole years and extra days. The flags mark the animal rather than the boy, an intentional act, and minority. The act was intentional, so there is a calamity; the Merciful One spares the minor but not the animal. -/
namespace Talmud.YoungAnimalStonedThoughBoyPitied
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "ת\"ש", "בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו", "קנאה", "ואינו", "נותן", "גט", "עד", "שיגדיל", "ומטמא", "כנדה", "לטמא", "משכב", "תחתון", "כעליון"]
def paragraph10 : List String := ["פוסל", "ואינו", "מאכיל", "ופוסל", "את", "הבהמה", "מעל", "גבי", "המזבח", "ונסקלת", "ע\"י", "ואם", "בא", "על", "אחת", "מכל", "העריות", "האמורות", "בתורה", "מומתים", "על", "ידו"]
def paragraph11 : List String := ["והא", "הכא", "קלון", "איכא", "תקלה", "ליכא", "וקתני", "נסקלת", "על", "ידו"]
def paragraph12 : List String := ["כיון", "דמזיד", "הוא", "תקלה", "נמי", "איכא", "ורחמנא", "הוא", "דחס", "עילויה", "עליה", "דידיה", "חס", "רחמנא", "אבהמה", "לא", "חס", "רחמנא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev acquiresYevama (years days : Nat) : Prop := 9 < years ∨ (years = 9 ∧ 1 ≤ days)
abbrev stoned (isAnimal intentional minor : Bool) := intentional && (isAnimal || !minor)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 9 = ["בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו", "קנאה"]) ∧
    (acquiresYevama 9 (n + 1) ∧ ¬ acquiresYevama 9 0) := by
  refine ⟨by decide, ?_⟩
  unfold acquiresYevama
  omega

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 65).take 8 = ["עליה", "דידיה", "חס", "רחמנא", "אבהמה", "לא", "חס", "רחמנא"]) ∧
    (stoned true true m = true ∧ stoned false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.YoungAnimalStonedThoughBoyPitied
