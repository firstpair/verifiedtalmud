import VerifiedTalmud.Catalog
/-! 64a:9–10. The first flag marks marrying her to a ḥalal, the second to one forbidden by a positive commandment. Even so he can marry her to one forbidden by a positive commandment and flaw her. Granted it is in his power to betroth her, is it in his power to have her divorced? Credibility needs both. -/
namespace Talmud.BetrothAndDivorceInHisPower
open Catalog

def paragraph9 : List String := ["הניחא", "לר'", "ישבב", "אי", "לטעמיה", "דנפשיה", "שפיר", "אלא", "אי", "לאפוקי", "מטעמא", "דר'", "סימאי", "קאתי", "הרי", "בידו", "להשיאה", "לחייבי", "עשה"]
def paragraph10 : List String := ["אמר", "רב", "אשי", "ותסברא", "רישא", "משום", "דבידו", "הוא", "נהי", "דבידו", "לקדשה", "בידו", "לגרשה", "ועוד", "אילו", "אמר", "האי", "דלא", "ניחא", "בגוה", "מי", "מצי", "מקדש", "ניהליה", "בעל", "כרחיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev powerToFlaw (halal positiveViolator : Bool) : Bool := halal || positiveViolator
abbrev inHisPower (betroth divorce : Bool) : Bool := betroth && divorce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yeshevav» then decide ((words.drop 1).take 2 = ["לר'", "ישבב"]) else
  if p = «rebbi-simai» then decide ((words.drop 11).take 2 = ["דר'", "סימאי"]) else
  if p = «rav-ashi» then decide ((words.drop 19).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 14).take 5 = ["הרי", "בידו", "להשיאה", "לחייבי", "עשה"]) ∧
    (powerToFlaw h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yeshevav» = true ∧
     inPassage «rebbi-simai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 27).take 5 = ["נהי", "דבידו", "לקדשה", "בידו", "לגרשה"]) ∧
    (inHisPower true false = false ∧ inHisPower true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothAndDivorceInHisPower
