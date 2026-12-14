import VerifiedTalmud.Catalog
/-! 51a:16–17. Rava examined Rav Pappa and his colleagues on a pillar ten handbreadths high and four wide, asking whether its diagonal is also required; they answered from Rav Ḥananya’s “like this shall be all who rest on Shabbat”. Rav Ḥananya is not modeled because the catalog entry for that name is ambiguous. Only a poor man, one on the road without bread, makes it by his feet. The flags mark being on the road and having bread. -/
namespace Talmud.PillarAndThePoorMansEruv
open Catalog

def paragraph16 : List String := ["א\"ר", "פפא", "בדיק", "לן", "רבא", "עמוד", "ברשות", "הרבים", "גבוה", "י'", "ורוחב", "ד'", "צריך", "הן", "ואלכסונן", "או", "לא", "ואמרינן", "ליה", "לאו", "היינו", "דרב", "חנניה", "דתניא", "רב", "חנניה", "אומר", "כזה", "יהו", "כל", "שובתי", "שבת:"]
def paragraph17 : List String := ["וזה", "הוא", "שאמרו", "העני", "מערב", "ברגליו", "אמר", "ר'", "מאיר", "אנו", "אין", "לנו", "אלא", "עני", "וכו':"]

def words : List String := paragraph16 ++ paragraph17
abbrev privateDomain (height width : Nat) : Prop := 10 ≤ height ∧ 4 ≤ width
abbrev eruvByFeet (onTheRoad hasBread : Bool) := onTheRoad && !hasBread

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 4 = ["פפא", "בדיק", "לן", "רבא"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["רבא", "עמוד"]) else
  if p = «rabbi-meir» then decide ((words.drop 39).take 3 = ["ר'", "מאיר", "אנו"]) else
  false

theorem textualCase (h w : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 7 = ["עמוד", "ברשות", "הרבים", "גבוה", "י'", "ורוחב", "ד'"]) ∧
    (10 ≤ h → 4 ≤ w → privateDomain h w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 5 = ["אנו", "אין", "לנו", "אלא", "עני"]) ∧
    (eruvByFeet r b = true ↔ (r = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.PillarAndThePoorMansEruv
