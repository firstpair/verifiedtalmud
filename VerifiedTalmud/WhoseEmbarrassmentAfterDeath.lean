import VerifiedTalmud.Catalog
/-! 86b:9–12. A minor capable of shame can fit either explanation. Death before awareness distinguishes them if the family suffers additional shame. Model the reply’s premise that no further family shame is added in the second case. This is an argument under discussion, with no endorsement of its characterization. -/
namespace Talmud.WhoseEmbarrassmentAfterDeath
open Catalog

def paragraph9 : List String := ["מכל", "מקום", "ניפשוט", "מינה", "דמשום", "זילותא", "הוא", "דאי", "משום", "כיסופא", "קטן", "בר", "כיסופא", "הוא", "כדאמר", "רב", "פפא", "דמיכלמו", "ליה", "ומיכלם", "הכא", "נמי", "דמיכלמו", "ליה", "ומיכלם"]
def paragraph10 : List String := ["רב", "פפא", "אמר", "הכי", "קמבעיא", "ליה", "משום", "כיסופא", "דידיה", "הוא", "והא", "מיית", "ליה", "או", "דלמא", "משום", "בושת", "משפחה"]
def paragraph11 : List String := ["תא", "שמע", "חרש", "וקטן", "יש", "לו", "בושת", "שוטה", "אין", "לו", "בושת", "אי", "אמרת", "בשלמא", "משום", "בושת", "משפחה", "היינו", "דקתני", "קטן", "אלא", "אי", "אמרת", "משום", "כיסופא", "דידיה", "קטן", "בר", "בושת", "הוא"]
def paragraph12 : List String := ["אלא", "מאי", "משום", "בושת", "דבני", "משפחה", "אפי'", "שוטה", "נמי", "שוטה", "אין", "לך", "בושת", "גדולה", "מזו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev award1287 (familyRule feels extraFamilyShame : Bool) := if familyRule then extraFamilyShame else feels

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 15).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 3 = ["דמיכלמו", "ליה", "ומיכלם"] ∧
     (words.drop 31).take 12 = ["משום", "כיסופא", "דידיה", "הוא", "והא", "מיית", "ליה", "או", "דלמא", "משום", "בושת", "משפחה"]) ∧
    (award1287 false true true = award1287 true true true ∧ award1287 false false true ≠ award1287 true false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 60).take 3 = ["היינו", "דקתני", "קטן"] ∧
     (words.drop 82).take 6 = ["שוטה", "אין", "לך", "בושת", "גדולה", "מזו"]) ∧
    (award1287 true m true = true ∧ award1287 true s false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.WhoseEmbarrassmentAfterDeath
