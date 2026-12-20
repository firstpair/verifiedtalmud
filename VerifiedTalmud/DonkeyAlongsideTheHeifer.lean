import VerifiedTalmud.Catalog
/-! 43a:1. For the first tanna identified as Rabbi Shimon, test the risk of a mistaken account of slaughter. For Rabbi, apply the requirement that the heifer be alone regardless of that risk. Assign no risk of mistaking this donkey for a second heifer. For the comparison cow use the baraita’s stated concern. -/
namespace Talmud.DonkeyAlongsideTheHeifer
open Catalog

def words : List String := ["דאפיק", "חמור", "בהדה"]
def context42bp13 : List String := ["ות\"ק", "הא", "כתיב", "אותה", "מאן", "ת\"ק", "ר\"ש", "היא", "דדריש", "טעמיה", "דקרא", "מאי", "בינייהו", "איכא", "בינייהו"]
def context42bp12 : List String := ["והוציא", "אותה", "שלא", "יוציא", "אחרת", "עמה", "כדתנן", "לא", "היתה", "פרה", "רוצה", "לצאת", "אין", "מוציאין", "עמה", "שחורה", "שלא", "יאמרו", "שחורה", "שחטו", "ואין", "מוציאין", "עמה", "אדומה", "שלא", "יאמרו", "שתים", "שחטו", "ר'", "אומר", "לא", "מן", "השם", "הוא", "זה", "אלא", "משום", "שנאמר", "(במדבר", "יט,", "ג)", "אותה", "לבדה"]


def barred (alone companion mistaken : Bool) := companion && (alone || mistaken)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context42bp13.drop 6).take 2 = ["ר\"ש", "היא"]) else
  if p = «rabi» then decide ((context42bp12.drop 28).take 2 = ["ר'", "אומר"]) else
  false

theorem twoReasons (c m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabi» = true ∧
     (context42bp12.drop 24).take 4 = ["שלא", "יאמרו", "שתים", "שחטו"] ∧
     (context42bp12.drop 41).take 2 = ["אותה", "לבדה"] ∧
     (words.drop 0).take 3 = ["דאפיק", "חמור", "בהדה"]) ∧
    (barred true c m ≠ barred false c m ↔ c = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem differentSpecies (m : Bool) :
    ((words.drop 1).take 2 = ["חמור", "בהדה"]) ∧
    ((barred false true m = barred true true m) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DonkeyAlongsideTheHeifer
