import VerifiedTalmud.Catalog
/-! 34b:8–11. The first flag marks the reading yit’har (he becomes pure of the first mark at once), the second a bridegroom on whom a new mark appeared. Only for a bridegroom, whose new mark waits seven days, does the reading matter. The flags are as above. On yit’har he is pure of the first mark and the new one waits for the seven feast days, so the grace period helps him; on veyit’har he stays impure from the first, so it would not. -/
namespace Talmud.YitharOrVeyithar
open Catalog

def paragraph8 : List String := ["בעי", "רב", "פפא", "יטהר", "תנן", "או", "ויטהר", "תנן"]
def paragraph9 : List String := ["למאי", "נפקא", "מינה", "לחתן", "שנראה", "בו", "נגע"]
def paragraph10 : List String := ["דתנן", "חתן", "שנראה", "בו", "נגע", "נותנין", "לו", "ז'", "ימים", "לו", "ולאצטליתו", "ולכסותו", "וכן", "ברגל", "נותנין", "לו", "כל", "ימי", "הרגל"]
def paragraph11 : List String := ["אי", "אמרת", "יטהר", "תנן", "מקמייתא", "טהר", "ליה", "לבתרייתא", "נטרין", "ליה", "ז'", "ימי", "משתה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev graceHelps (yitharReading bridegroom : Bool) : Bool := yitharReading && bridegroom

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["בעי", "רב", "פפא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 7 = ["למאי", "נפקא", "מינה", "לחתן", "שנראה", "בו", "נגע"]) ∧
    (graceHelps y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 38).take 6 = ["מקמייתא", "טהר", "ליה", "לבתרייתא", "נטרין", "ליה"]) ∧
    (graceHelps true b = b ∧ graceHelps false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YitharOrVeyithar
