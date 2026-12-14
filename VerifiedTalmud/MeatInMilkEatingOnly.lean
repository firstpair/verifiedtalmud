import VerifiedTalmud.Catalog
/-! 10a:2–3. A true flag marks eating and a false flag other benefit. Count the food that may be given to others and the earlier time of fitness as one reason each. -/
namespace Talmud.MeatInMilkEatingOnly
open Catalog

def paragraph2 : List String := ["דתניא", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "ר'", "שמעון", "בשר", "בחלב", "אסור", "באכילה", "ומותר", "בהנאה", "שנאמר", "(דברים", "יד,", "ב)", "כי", "עם", "קדוש", "אתה", "לה'", "אלהיך", "ולהלן", "הוא", "אומר", "(שמות", "כב,", "ל)", "ואנשי", "קודש", "תהיון", "לי", "מה", "להלן", "אסור", "באכילה", "ומותר", "בהנאה", "אף", "כאן", "אסור", "באכילה", "ומותר", "בהנאה"]
def paragraph3 : List String := ["חדא", "ועוד", "קאמר", "חדא", "דאוכל", "שאתה", "יכול", "להאכילו", "לאחרים", "הוא", "ועוד", "לדידיה", "נמי", "הרי", "היתה", "לו", "שעת", "הכושר"]

def words : List String := paragraph2 ++ paragraph3
abbrev permitted (eating : Bool) := !eating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 2 = ["שמעון", "בשר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 4 = ["אסור", "באכילה", "ומותר", "בהנאה"]) ∧
    (permitted e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 47).take 3 = ["חדא", "ועוד", "קאמר"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MeatInMilkEatingOnly
