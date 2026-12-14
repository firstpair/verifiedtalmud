import VerifiedTalmud.Catalog
/-! 18b:3–4. Ages are counted in months. The next verse begins its bracket at five years, so the earlier one ends before it; the Gemara says the verses offset each other, so the mishna can follow Rabbi. Positions run from the head, 0, to the feet, 10; neither end is included. -/
namespace Talmud.LeprousMarkHeadToFeet
open Catalog

def paragraph3 : List String := ["אפי'", "תימא", "רבי", "שקולי", "משקלי", "קראי", "מכדי", "כתיב", "(ויקרא", "כז,", "ו)", "מבן", "חודש", "ועד", "בן", "חמש", "שנים", "תו", "מבן", "חמש", "(ועד", "בן", "כ')", "למה", "לי", "הילכך", "אישתקלו", "להו"]
def paragraph4 : List String := ["אמר", "מר", "ראשו", "ולא", "ראשו", "בכלל", "רגליו", "ולא", "רגליו", "בכלל", "מנלן", "איבעית", "אימא", "שאני", "סימנים", "דגופו", "מסימנים", "דראשו", "איבעית", "אימא", "(ויקרא", "יג,", "יב)", "לכל", "מראה", "עיני", "הכהן:"]

def words : List String := paragraph3 ++ paragraph4
abbrev within (lo hi x : Nat) : Bool := lo < x && x < hi
abbrev upToExclusive (lo hi x : Nat) : Bool := lo ≤ x && x < hi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 11).take 6 = ["מבן", "חודש", "ועד", "בן", "חמש", "שנים"] ∧
     (words.drop 17).take 3 = ["תו", "מבן", "חמש"]) ∧
    (upToExclusive 1 60 59 = true ∧ upToExclusive 1 60 60 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 30).take 8 = ["ראשו", "ולא", "ראשו", "בכלל", "רגליו", "ולא", "רגליו", "בכלל"]) ∧
    (within 0 10 0 = false ∧ within 0 10 10 = false ∧ within 0 10 5 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeprousMarkHeadToFeet
