import VerifiedTalmud.Catalog
/-! 154a:1–3. Penalty 0 is none, 1 a sin offering and 2 stoning. The first flag marks driving an animal, as against other labors. This is the answer given to Rava’s objection from the baraita. -/
namespace Talmud.DriverBehindAnimal
open Catalog

def paragraph1 : List String := ["רב", "זביד", "מתני", "הכי", "אמר", "רמי", "בר", "חמא", "המחמר", "אחר", "בהמה", "בשבת", "בשוגג", "אינו", "חייב", "חטאת", "במזיד", "חייב", "סקילה"]
def paragraph2 : List String := ["מתיב", "רבא", "המחלל", "את", "השבת", "בדבר", "שחייבין", "על", "שגגתו", "חטאת", "חייבין", "על", "זדונו", "סקילה", "הא", "אין", "חייבין", "על", "שגגתו", "חטאת", "אין", "חייבין", "על", "זדונו", "סקילה"]
def paragraph3 : List String := ["מי", "קתני", "הא", "אין", "חייבין", "כו'", "הכי", "קאמר", "דבר", "שחייבין", "על", "שגגתו", "חטאת", "חייבין", "על", "זדונו", "סקילה", "ויש", "דבר", "שאין", "חייבין", "על", "שגגתו", "חטאת", "וחייבין", "על", "זדונו", "סקילה", "ומאי", "ניהו", "מחמר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev penalty (driving unwitting : Bool) : Nat := if unwitting then (if driving then 0 else 1) else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 2 = ["רב", "זביד"]) else
  if p = «rami-b-hama» then decide ((words.drop 5).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 19).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 7 = ["בשוגג", "אינו", "חייב", "חטאת", "במזיד", "חייב", "סקילה"]) ∧
    (penalty true u = 0 ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 72).take 3 = ["ומאי", "ניהו", "מחמר"]) ∧
    (penalty d true = 0 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DriverBehindAnimal
