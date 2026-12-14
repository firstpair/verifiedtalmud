import VerifiedTalmud.Catalog
/-! 40a:13–15. Count in half-ransoms: a full ransom is two halves. If each of two partners pays half, the total is right, one ransom. Two full ransoms make four halves, twice what the Torah demands; yet half each is not a full ransom from either. Rav Naḥman, praised to whom Rava spoke, is written by abbreviation and not named here. -/
namespace Talmud.PartnersPayingOneRansom
open Catalog

def paragraph13 : List String := ["משבח", "ליה", "רבא", "לר\"נ", "בדרב", "אחא", "בר", "יעקב", "דאדם", "גדול", "הוא", "א\"ל", "לכשיבא", "לידך", "הביאהו", "לידי"]
def paragraph14 : List String := ["כי", "אתא", "לגביה", "א\"ל", "בעי", "מינאי", "מילתא", "בעא", "מיניה", "שור", "של", "שני", "שותפין", "כיצד", "משלמין", "כופר"]
def paragraph15 : List String := ["משלם", "האי", "כופר", "והאי", "כופר", "כופר", "אחד", "אמר", "רחמנא", "ולא", "שני", "כופרין", "האי", "חצי", "כופר", "והאי", "חצי", "כופר", "כופר", "שלם", "אמר", "רחמנא", "ולא", "חצי", "כופר"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev totalHalves (eachHalves partners : Nat) : Nat := eachHalves * partners

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["משבח", "ליה", "רבא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 4).take 4 = ["בדרב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 25).take 7 = ["שור", "של", "שני", "שותפין", "כיצד", "משלמין", "כופר"]) ∧
    (p = 2 → totalHalves 1 p = 2) := by
  refine ⟨by decide, ?_⟩
  unfold totalHalves
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 37).take 7 = ["כופר", "אחד", "אמר", "רחמנא", "ולא", "שני", "כופרין"]) ∧
    (totalHalves 2 2 = 4 ∧ totalHalves 2 2 ≠ 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnersPayingOneRansom
