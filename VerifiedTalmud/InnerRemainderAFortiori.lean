import VerifiedTalmud.Catalog
/-! 52b:10–11. The first flag marks blood first placed where only the remainder belongs, the second that the remainder there is obligatory. Rava says that on Rami bar Ḥama’s reading the baraita could have argued a fortiori, so it would not need the verse. The flags are as before. The inner offerings’ remainder must be poured outside, yet blood first placed outside does not atone; upper blood whose remainder need not go below, first placed below, should all the more not atone. -/
namespace Talmud.InnerRemainderAFortiori
open Catalog

def paragraph10 : List String := ["א\"ל", "רבא", "אי", "הכי", "תיתי", "בק\"ו"]
def paragraph11 : List String := ["מה", "שיריים", "הפנימיים", "שסופן", "חובה", "בחוץ", "עשאן", "בתחלה", "בחוץ", "לא", "כיפר", "הניתנין", "למעלה", "שאין", "סופן", "חובה", "למטה", "ועשאן", "בתחלה", "למטה", "אינו", "דין", "שלא", "כיפר"]

def words : List String := paragraph10 ++ paragraph11
abbrev atonesFirstPlacedThere (spotOfRemainder remainderObligatory : Bool) : Bool := !spotOfRemainder

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["א\"ל", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["אי", "הכי", "תיתי", "בק\"ו"]) ∧
    (atonesFirstPlacedThere true true = false → atonesFirstPlacedThere true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["עשאן", "בתחלה", "בחוץ", "לא", "כיפר"]) ∧
    (atonesFirstPlacedThere true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.InnerRemainderAFortiori
