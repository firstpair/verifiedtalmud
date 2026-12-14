import VerifiedTalmud.Catalog
/-! 44b:2–4. War 0 is elective, 1 a war of mitzva, 2 an obligatory war. The first tanna: everyone goes in wars of mitzva. Rabbi Yehuda: the exemptions apply in wars of mitzva, and everyone goes only in obligatory wars. Rabbi Yosei and Rabbi Yosei HaGelili differ over a rabbinic transgression; the baraita follows Rabbi Yosei HaGelili. The first flag marks his view, the second a sin that is only rabbinic. -/
namespace Talmud.RabbinicSinReturnsFromWar
open Catalog

def paragraph2 : List String := ["בד\"א", "במלחמות", "הרשות", "אבל", "במלחמות", "מצוה", "הכל", "יוצאין", "אפילו", "חתן", "מחדרו", "וכלה", "מחופתה", "אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "במלחמות", "מצוה", "אבל", "במלחמות", "חובה", "הכל", "יוצאין", "אפי'", "חתן", "מחדרו", "וכלה", "מחופתה"]
def paragraph3 : List String := ["גמ׳", "מאי", "איכא", "בין", "רבי", "יוסי", "לר\"י", "הגלילי", "איכא", "בינייהו", "עבירה", "דרבנן"]
def paragraph4 : List String := ["כמאן", "אזלא", "הא", "דתניא", "שח", "בין", "תפילה", "לתפילה", "עבירה", "היא", "בידו", "וחוזר", "עליה", "מעורכי", "המלחמה", "כמאן", "כר\"י", "הגלילי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev allGo (yehuda : Bool) (kind : Nat) : Bool := if yehuda then kind == 2 else decide (kind ≥ 1)
abbrev returns (galili rabbinicOnly : Bool) : Bool := !rabbinicOnly || galili

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 4 = ["אמר", "רבי", "יהודה", "במה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 34).take 3 = ["בין", "רבי", "יוסי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 38).take 1 = ["הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 21).take 5 = ["אבל", "במלחמות", "חובה", "הכל", "יוצאין"]) ∧
    (allGo false 1 = true ∧ allGo true 1 = false ∧ allGo true 2 = true ∧ allGo false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 47).take 7 = ["שח", "בין", "תפילה", "לתפילה", "עבירה", "היא", "בידו"]) ∧
    (returns true r = true ∧ returns false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RabbinicSinReturnsFromWar
