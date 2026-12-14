import VerifiedTalmud.Catalog
/-! 38b:18–20. The four-word opening and four-word continuation of the first case precede the second mode of establishing residence. The question linking the case to Rabbi Yohanan ben Nuri comes after the explanation about remaining silent. It is not part of Rav Yehuda’s original list. -/
namespace Talmud.JudahConsecutiveEruvin
open Catalog

def paragraph18 : List String := ["אלא", "הא", "דאמר", "רב", "יהודה", "עירב", "ברגליו", "יום", "ראשון", "מערב", "ברגליו", "יום", "שני", "עירב", "בפת", "ביום", "ראשון", "מערב", "בפת", "ביום", "שני", "הא", "קא", "מכין", "מיו\"ט", "לשבת"]
def paragraph19 : List String := ["א\"ל", "מי", "סברת", "דאזיל", "ואמר", "מידי", "דאזיל", "ושתיק", "ויתיב"]
def paragraph20 : List String := ["כמאן", "כרבי", "יוחנן", "בן", "נורי", "דאמר", "חפצי", "הפקר", "קונין", "שביתה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
def onFoot : Nat := 5
def withBread : Nat := 13
def silence : Nat := 32
def proposed : Nat := 36

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 1 = ["יהודה"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 39).take 1 = ["נורי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 3).take 10 = ["רב", "יהודה", "עירב", "ברגליו", "יום", "ראשון", "מערב", "ברגליו", "יום", "שני"] ∧
     (words.drop 13).take 8 = ["עירב", "בפת", "ביום", "ראשון", "מערב", "בפת", "ביום", "שני"]) ∧
    (withBread = onFoot + 8) := by
  refine ⟨by decide, ?_⟩
  unfold withBread onFoot
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 32).take 3 = ["דאזיל", "ושתיק", "ויתיב"] ∧
     (words.drop 35).take 5 = ["כמאן", "כרבי", "יוחנן", "בן", "נורי"]) ∧
    (withBread < silence ∧ silence < proposed) := by
  refine ⟨by decide, ?_⟩
  unfold withBread silence proposed
  decide

end Talmud.JudahConsecutiveEruvin
