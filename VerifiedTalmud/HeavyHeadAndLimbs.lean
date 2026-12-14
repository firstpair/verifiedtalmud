import VerifiedTalmud.Catalog
/-! 9a:1–4. The flags record the pregnancy and that her head and limbs were heavy when she saw blood. At that time she did not yet feel heavy. -/
namespace Talmud.HeavyHeadAndLimbs
open Catalog

def paragraph1 : List String := ["קושי", "סמוך", "ללידה", "רחמנא", "טהריה", "אמר", "רב", "פפי", "הנח", "מעת", "לעת", "דרבנן"]
def paragraph2 : List String := ["רב", "פפא", "אמר", "מידי", "הוא", "טעמא", "אלא", "משום", "דראשה", "כבד", "עליה", "ואבריה", "כבדין", "עליה", "הכא", "נמי", "ראשה", "ואבריה", "כבדין", "עליה"]
def paragraph3 : List String := ["בעא", "מיניה", "רבי", "ירמיה", "מרבי", "זירא", "ראתה", "ואח\"כ", "הוכר", "עוברה", "מהו", "כיון", "דבעידנא", "דחזאי", "לא", "הוכר", "עוברה", "מטמיא", "או", "דלמא", "כיון", "דסמוך", "לה", "חזאי", "לא", "מטמיא"]
def paragraph4 : List String := ["א\"ל", "מידי", "הוא", "טעמא", "אלא", "משום", "דראשה", "כבד", "עליה", "ואבריה", "כבדין", "עליה", "בעידנא", "דחזאי", "אין", "ראשה", "כבד", "עליה", "ואין", "אבריה", "כבדין", "עליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev timeSuffices (pregnant feltHeavyWhenSeen : Bool) := pregnant && feltHeavyWhenSeen

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 5).take 3 = ["אמר", "רב", "פפי"]) else
  if p = «rav-pappa» then decide ((words.drop 12).take 4 = ["רב", "פפא", "אמר", "מידי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 34).take 4 = ["רבי", "ירמיה", "מרבי", "זירא"]) else
  if p = «rav-zera» then decide ((words.drop 36).take 3 = ["מרבי", "זירא", "ראתה"]) else
  false

theorem textualCase (p h : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 19).take 13 = ["משום", "דראשה", "כבד", "עליה", "ואבריה", "כבדין", "עליה", "הכא", "נמי", "ראשה", "ואבריה", "כבדין", "עליה"]) ∧
    (timeSuffices p h = true ↔ p = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 70).take 10 = ["בעידנא", "דחזאי", "אין", "ראשה", "כבד", "עליה", "ואין", "אבריה", "כבדין", "עליה"]) ∧
    (timeSuffices p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HeavyHeadAndLimbs
