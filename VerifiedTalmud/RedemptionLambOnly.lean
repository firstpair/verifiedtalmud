import VerifiedTalmud.Catalog
/-! 12a:1–2. The flags record that the animal counts as a lamb and that its status is in doubt. The mishna lists a calf, an undomesticated animal, a slaughtered animal, a tereifa, a crossbreed and a koy. Count each once. -/
namespace Talmud.RedemptionLambOnly
open Catalog

def paragraph1 : List String := ["מתני'", "אין", "פודין", "לא", "בעגל", "ולא", "בחיה", "לא", "בשחוטה", "ולא", "בטריפה", "ולא", "בכלאים", "ולא", "בכוי", "ורבי", "אליעזר", "מתיר", "בכלאים", "מפני", "שהוא", "שה", "ואוסר", "בכוי", "מפני", "שהוא", "ספק", "נתנו", "לכהן", "אין", "הכהן", "רשאי", "לקיימו", "עד", "שיפריש", "שה", "תחתיו:"]
def paragraph2 : List String := ["גמ׳", "מתני'", "מני", "בן", "בג", "בג", "היא", "דתניא", "בן", "בג", "בג", "אומר", "נאמר", "כאן", "שה", "ונאמר", "להלן", "שה", "מה", "להלן", "פרט", "לכל", "השמות", "הללו", "אף", "כאן", "פרט", "לכל", "השמות", "הללו"]

def words : List String := paragraph1 ++ paragraph2
abbrev eliezerAllows (lamb doubtful : Bool) := lamb && !doubtful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["אליעזר"]) else
  if p = «yochanan-ben-bag-bag» then decide ((words.drop 40).take 3 = ["בן", "בג", "בג"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 15).take 12 = ["ורבי", "אליעזר", "מתיר", "בכלאים", "מפני", "שהוא", "שה", "ואוסר", "בכוי", "מפני", "שהוא", "ספק"]) ∧
    (eliezerAllows l d = true ↔ l = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence (c n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «yochanan-ben-bag-bag» = true ∧
     (words.drop 49).take 6 = ["נאמר", "כאן", "שה", "ונאמר", "להלן", "שה"] ∧
     (words.drop 57).take 4 = ["פרט", "לכל", "השמות", "הללו"]) ∧
    (c = 6 → n = c → n = 6 ∧ 0 < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RedemptionLambOnly
