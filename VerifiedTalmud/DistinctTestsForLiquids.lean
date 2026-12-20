import VerifiedTalmud.Catalog
/-! 144a:1. Restrict to animal milk and the stated blood example. In this comparison intention distinguishes the Sages’ view from the inclusion proposed by Rabbi Akiva. Treat the medical example as a use of milk for a purpose other than drinking. Use the baskets of fruit as a separate test, initially treating unspecified seepage as unintentional. The two coordinates track milk on the narrower reading and juice from these fruits. -/
namespace Talmud.DistinctTestsForLiquids
open Catalog

def words : List String := ["שלא", "לרצון", "שדם", "מגפתה", "טהור", "אמר", "להן", "מחמיר", "אני", "בחלב", "מבדם", "שהחולב", "לרפואה", "טמא", "והמקיז", "לרפואה", "טהור", "אמרו", "לו", "סלי", "זיתים", "וענבים", "יוכיחו", "שהמשקין", "היוצאין", "מהן", "לרצון", "טמאין", "שלא", "לרצון", "טהורים"]
def context143bp8 : List String := ["אמר", "ר'", "עקיבא", "קל", "וחומר", "הוא", "ומה", "חלב", "האשה", "שאינו", "מיוחד", "אלא", "לקטנים", "מטמא", "לרצון", "ושלא", "לרצון", "חלב", "הבהמה", "שמיוחד", "בין", "לקטנים", "בין", "לגדולים", "אינו", "דין", "שיטמא", "בין", "לרצון", "ובין", "שלא", "לרצון", "אמרו", "לו", "אם", "טמא", "חלב", "האשה", "שלא", "לרצון", "שדם", "מגפתה", "טמא", "יטמא", "חלב", "הבהמה"]
def context144ap2 : List String := ["מאי", "לאו", "לרצון", "דניחא", "ליה", "שלא", "לרצון", "בסתמא", "ומה", "זיתים", "וענבים", "דבני", "סחיטה", "נינהו", "שלא", "לרצון", "ולא", "כלום", "תותים", "ורמונים", "דלאו", "בני", "סחיטה", "נינהו", "לא", "כ\"ש"]


def liquid (akiva milk blood intended : Bool) :=
  if milk then akiva || intended else if blood then false else intended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context143bp8.drop 0).take 3 = ["אמר", "ר'", "עקיבא"]) else
  false

theorem boundaryForMilk (i : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context143bp8.drop 17).take 7 = ["חלב", "הבהמה", "שמיוחד", "בין", "לקטנים", "בין", "לגדולים"] ∧
     (words.drop 0).take 5 = ["שלא", "לרצון", "שדם", "מגפתה", "טהור"] ∧
     (words.drop 11).take 6 = ["שהחולב", "לרפואה", "טמא", "והמקיז", "לרפואה", "טהור"]) ∧
    (liquid true true false i ≠ liquid false true false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem testByFruit (i : Bool) :
    ((context144ap2.drop 5).take 3 = ["שלא", "לרצון", "בסתמא"] ∧
     (words.drop 19).take 4 = ["סלי", "זיתים", "וענבים", "יוכיחו"] ∧
     (words.drop 26).take 5 = ["לרצון", "טמאין", "שלא", "לרצון", "טהורים"]) ∧
    (liquid false true false i = liquid false false false i ∧ (liquid false false false i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.DistinctTestsForLiquids
