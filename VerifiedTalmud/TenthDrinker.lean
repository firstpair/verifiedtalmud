import VerifiedTalmud.Catalog
/-! 30b:6–7. Count the drinkers in order as the teaching about the uncovered barrel does. Nine survived and one died, as in the parallel case of the barrel that Rabbi Yirmeya explains by venom that sinks. -/
namespace Talmud.TenthDrinker
open Catalog

def paragraph6 : List String := ["של", "בחור", "שוקע", "למאי", "הלכתא", "דתניא", "חבית", "שנתגלה", "אע\"פ", "ששתו", "ממנה", "תשעה", "ולא", "מתו", "לא", "ישתה", "ממנה", "עשירי", "מעשה", "היה", "ששתו", "ממנו", "תשעה", "ולא", "מתו", "ושתה", "עשירי", "ומת", "אמר", "ר'", "ירמיה", "זהו", "שוקע"]
def paragraph7 : List String := ["וכן", "אבטיח", "שנתגלתה", "אע\"פ", "שאכלו", "ממנה", "ט'", "בני", "אדם", "ולא", "מתו", "לא", "יאכל", "ממנה", "עשירי", "מעשה", "היה", "ואכלו", "ממנה", "תשעה", "ולא", "מתו", "ואכל", "עשירי", "ומת", "א\"ר", "זהו", "שוקע"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 30).take 1 = ["ירמיה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 9).take 5 = ["ששתו", "ממנה", "תשעה", "ולא", "מתו"]) ∧
    (n = 9 → n + 1 = 10) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a d : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 55).take 3 = ["ואכל", "עשירי", "ומת"]) ∧
    (a = 9 → d = 1 → a + d = 10 ∧ d ≤ a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenthDrinker
