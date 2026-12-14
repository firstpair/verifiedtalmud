import VerifiedTalmud.Catalog
/-! 52b:3–4. The Master’s baraita permits it, the other forbids it. The flags mark a coin eroded beyond use and a hole pierced in the middle. Rabbi Elazar, or Rav Huna in his name: a hole in the middle spoils the coin, so it may be hung; a hole at the side leaves it usable for deceit. -/
namespace Talmud.PiercedCoinInTheMiddleOrAtTheSide
open Catalog

def paragraph3 : List String := ["אמר", "מר", "יקבנה", "ויתלנה", "בצואר", "בנו", "או", "בצואר", "בתו", "ורמינהי", "לא", "יעשנה", "משקל", "בין", "משקלותיו", "ולא", "יזרקנה", "בין", "גרוטותיו", "ולא", "יקבנה", "ויתלנה", "בצואר", "בנו", "ובצואר", "בתו", "אלא", "או", "ישחוק", "או", "יתוך", "או", "יקוץ", "או", "יוליך", "לים", "המלח"]
def paragraph4 : List String := ["אמר", "ר'", "אלעזר", "ואמרי", "לה", "רב", "הונא", "אמר", "ר'", "אלעזר", "לא", "קשיא", "כאן", "באמצע", "כאן", "מן", "הצד:"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayHang (tooEroded piercedInMiddle : Bool) := tooEroded && piercedInMiddle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 39).take 1 = ["אלעזר"]) else
  if p = «rav-huna» then decide ((words.drop 42).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 19).take 7 = ["ולא", "יקבנה", "ויתלנה", "בצואר", "בנו", "ובצואר", "בתו"]) ∧
    (mayHang t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 49).take 5 = ["כאן", "באמצע", "כאן", "מן", "הצד:"]) ∧
    (mayHang true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PiercedCoinInTheMiddleOrAtTheSide
