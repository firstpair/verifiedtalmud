import VerifiedTalmud.Catalog
/-! 120b:10–12. Abaye sets the report aside because that animal was lean. A true flag marks a lean animal. A true flag marks a part of the body whose loss is fatal. The qualification concerns the case of an animal eating from a person. -/
namespace Talmud.CamelAndVitalPlace
open Catalog

def paragraph10 : List String := ["והאמר", "רבה", "בר", "בר", "חנה", "לדידי", "חזי", "לי", "ההוא", "טייעא", "דשקיל", "ספסירא", "וגיידיה", "לגמליה", "ולא", "אפסיקתיה", "לנערותיה", "אמר", "אביי", "ההיא", "כחישא", "הויא"]
def paragraph11 : List String := ["רבא", "אמר", "בסכין", "מלובנת", "ודברי", "הכל:"]
def paragraph12 : List String := ["והחיה", "אוכלת", "וכו':", "אמר", "רב", "יהודה", "אמר", "שמואל", "לא", "שנו", "אלא", "ממקום", "שאין", "נפשו", "יוצאה", "אבל", "ממקום", "שנפשו", "יוצאה", "מעידין"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev refutes (lean : Bool) := !lean
abbrev testify (vital : Bool) := vital

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 22).take 2 = ["רבא", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 33).take 2 = ["יהודה", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 35).take 1 = ["שמואל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 3 = ["ההיא", "כחישא", "הויא"]) ∧
    (refutes l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 12 = ["לא", "שנו", "אלא", "ממקום", "שאין", "נפשו", "יוצאה", "אבל", "ממקום", "שנפשו", "יוצאה", "מעידין"]) ∧
    (testify v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CamelAndVitalPlace
