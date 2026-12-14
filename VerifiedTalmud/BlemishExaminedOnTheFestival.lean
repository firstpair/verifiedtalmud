import VerifiedTalmud.Catalog
/-! 26b:1–2. The first flag marks a firstborn born with its blemish, the second a blemish arising on the Festival. One born with its blemish counts as prepared. The first flag marks examining ab initio, the second Rabba bar Rav Huna’s view. Rav Naḥman’s father taught only that an examination already done stands. -/
namespace Talmud.BlemishExaminedOnTheFestival
open Catalog

def paragraph1 : List String := ["בי\"ט", "ר'", "שמעון", "אומר", "אין", "זה", "מן", "המוכן", "ושוין", "שאם", "נולד", "הוא", "ומומו", "עמו", "שזה", "מן", "המוכן"]
def paragraph2 : List String := ["דרש", "רבה", "בר", "רב", "הונא", "נולד", "הוא", "ומומו", "עמו", "מבקרין", "אותו", "בי\"ט", "לכתחלה", "א\"ל", "רב", "נחמן", "אבא", "תני", "אם", "עבר", "ובקרו", "מבוקר", "ואת", "אמרת", "מבקרין", "אותו", "לכתחלה"]

def words : List String := paragraph1 ++ paragraph2
abbrev prepared (bornBlemished blemishOnFestival : Bool) : Bool := bornBlemished || !blemishOnFestival
abbrev mayExamine (abInitio rabbaView : Bool) : Bool := !abInitio || rabbaView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 4 = ["ר'", "שמעון", "אומר", "אין"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 17).take 5 = ["דרש", "רבה", "בר", "רב", "הונא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 30).take 4 = ["א\"ל", "רב", "נחמן", "אבא"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 9 = ["ושוין", "שאם", "נולד", "הוא", "ומומו", "עמו", "שזה", "מן", "המוכן"]) ∧
    (prepared true x = true ∧ prepared false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 35).take 4 = ["אם", "עבר", "ובקרו", "מבוקר"]) ∧
    (mayExamine false r = true ∧ mayExamine true false = false ∧ mayExamine true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BlemishExaminedOnTheFestival
