import VerifiedTalmud.Catalog
/-! 16b:1–4. Code 2 is an olive-bulk and code 1 a lentil-bulk. The resolution applies Rav’s olive-bulk to creatures while alive. The resolution applies the lentil-bulk to dead creatures. Abaye’s objection that follows is not modeled. -/
namespace Talmud.CreepingThingsOliveOrLentil
open Catalog

def paragraph1 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "אכילת", "שרצים", "לוקה", "עליו", "בכזית", "מאי", "טעמא", "אכילה", "כתיב", "בהו"]
def paragraph2 : List String := ["והתני", "רבי", "יוסי", "בר", "ר'", "חנינא", "קמיה", "דרבי", "יוחנן", "(ויקרא", "כ,", "כה)", "והבדלתם", "בין", "הבהמה", "הטהורה", "לטמאה", "ובין", "העוף", "הטמא", "לטהור", "ולא", "תשקצו", "את", "נפשותיכם", "בבהמה", "ובעוף", "ובכל", "אשר", "תרמוש", "האדמה", "אשר", "הבדלתי", "לכם", "לטמא", "פתח", "הכתוב", "באכילה", "וסיים", "בטומאה"]
def paragraph3 : List String := ["מה", "טומאה", "בכעדשה", "אף", "אכילה", "בכעדשה", "וקלסיה", "ר'", "יוחנן", "וקשיא", "לדרב"]
def paragraph4 : List String := ["לא", "קשיא", "כאן", "במיתתן", "כאן", "בחייהן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev measure (dead : Bool) : Nat := if dead then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 6 = ["אמר", "רב", "יהודה", "אמר", "רב", "אכילת"]) else
  if p = «rav» then decide ((words.drop 3).take 4 = ["אמר", "רב", "אכילת", "שרצים"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 15).take 6 = ["והתני", "רבי", "יוסי", "בר", "ר'", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 3 = ["קמיה", "דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["אכילת", "שרצים", "לוקה", "עליו", "בכזית"]) ∧
    (measure false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 6 = ["מה", "טומאה", "בכעדשה", "אף", "אכילה", "בכעדשה"]) ∧
    (measure true = 1 ∧ measure true < measure false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CreepingThingsOliveOrLentil
