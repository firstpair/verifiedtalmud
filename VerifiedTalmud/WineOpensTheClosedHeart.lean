import VerifiedTalmud.Catalog
/-! 12b:8–9. The first flag marks one accustomed to wine, the second that he drinks. A firstborn takes a double portion; the open question is whether a yavam also takes his brother’s portion. -/
namespace Talmud.WineOpensTheClosedHeart
open Catalog

def paragraph8 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "הרגיל", "ביין", "אפילו", "לבו", "אטום", "כבתולה", "יין", "מפקחו", "שנאמר", "(זכריה", "ט,", "יז)", "ותירוש", "ינובב", "בתולות:"]
def paragraph9 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "פשיטא", "חלק", "בכור", "וחלק", "פשוט", "יהבינן", "ליה", "אחד", "מצרא", "יבם", "מאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev opened (accustomed drinks : Bool) := accustomed && drinks
abbrev portions (firstborn yavam : Bool) : Nat := (if firstborn then 2 else 1) + (if yavam then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 6).take 6 = ["הרגיל", "ביין", "אפילו", "לבו", "אטום", "כבתולה"]) ∧
    (opened true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 28).take 6 = ["חלק", "בכור", "וחלק", "פשוט", "יהבינן", "ליה"]) ∧
    (portions true false = 2 ∧ portions false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineOpensTheClosedHeart
