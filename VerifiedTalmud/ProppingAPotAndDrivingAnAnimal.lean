import VerifiedTalmud.Catalog
/-! 33a:2–3. The first flag marks Rabbi Shimon’s view (no set-aside), the second that the object is firewood, given only for burning. The Rabbis forbid; Rabbi Shimon permits. The baraita’s Rabbi Shimon is taken as Rabbi Shimon bar Yoḥai. Rabbi Elazar son of Rabbi Shimon permits it. The Gemara answers that here even Rabbi Shimon would forbid, as it looks like going to market, so the son’s ruling is not his father’s view on set-aside items. -/
namespace Talmud.ProppingAPotAndDrivingAnAnimal
open Catalog

def paragraph2 : List String := ["ואין", "סומכין", "את", "הקדרה", "בבקעת", "וכן", "בדלת", "בדלת", "ס\"ד", "אלא", "אימא", "וכן", "הדלת:", "תנו", "רבנן", "אין", "סומכין", "את", "הקדרה", "בבקעת", "וכן", "הדלת", "לפי", "שלא", "נתנו", "עצים", "אלא", "להסקה", "ורבי", "שמעון", "מתיר"]
def paragraph3 : List String := ["ואין", "מנהיגין", "את", "הבהמה", "במקל", "ביו\"ט", "ור'", "אלעזר", "בר'", "שמעון", "מתיר", "לימא", "ר'", "אלעזר", "בר'", "שמעון", "כאבוה", "סבירא", "ליה", "דלית", "ליה", "מוקצה", "לא", "בהא", "אפילו", "ר'", "שמעון", "מודה", "משום", "דמחזי", "כמאן", "דאזיל", "לחנגא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayProp (simeon : Bool) (firewood : Bool) : Bool := simeon || !firewood
abbrev mayDrive (p : Person) : Bool := decide (p = «rabbi-elazar-b-shimon»)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 3 = ["ורבי", "שמעון", "מתיר"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 37).take 4 = ["ור'", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 22).take 9 = ["לפי", "שלא", "נתנו", "עצים", "אלא", "להסקה", "ורבי", "שמעון", "מתיר"]) ∧
    (mayProp s f = true ↔ (s = true ∨ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 31).take 11 = ["ואין", "מנהיגין", "את", "הבהמה", "במקל", "ביו\"ט", "ור'", "אלעזר", "בר'", "שמעון", "מתיר"]) ∧
    (mayDrive «rabbi-elazar-b-shimon» = true ∧ mayDrive «shimon-bar-yochai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProppingAPotAndDrivingAnAnimal
