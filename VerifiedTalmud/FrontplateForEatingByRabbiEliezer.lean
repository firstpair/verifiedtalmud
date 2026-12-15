import VerifiedTalmud.Catalog
/-! 25b:16–17. The first flag marks Rabbi Eliezer’s view, the second impurity of parts to be eaten. The baraita in which sprinkling does not help meat that left the courtyard is Rabbi Eliezer’s, and it teaches that the frontplate accepts for parts to be eaten. Plain Rabbi Eliezer is taken to be Rabbi Eliezer ben Hyrcanus. The first flag marks Rabbi Eliezer’s view, the second impurity of parts to be eaten. Rav Ḥisda assigns the baraitot to different tanna’im: for Rabbi Eliezer the frontplate accepts for parts to be eaten, for the Rabbis it does not. -/
namespace Talmud.FrontplateForEatingByRabbiEliezer
open Catalog

def paragraph16 : List String := ["מאן", "שמעת", "ליה", "דאמר", "אין", "זריקה", "מועלת", "ליוצא", "רבי", "אליעזר", "וקתני", "דמרצה", "ציץ", "על", "אכילות"]
def paragraph17 : List String := ["אלא", "אמר", "רב", "חסדא", "לא", "קשיא", "הא", "רבי", "אליעזר", "הא", "רבנן"]

def words : List String := paragraph16 ++ paragraph17
abbrev plateAccepts (eliezer forEating : Bool) : Bool := !forEating || eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 3 = ["רבי", "אליעזר", "וקתני"]) else
  if p = «rav-chisda» then decide ((words.drop 16).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 10).take 5 = ["וקתני", "דמרצה", "ציץ", "על", "אכילות"]) ∧
    (plateAccepts true e = true ∧ plateAccepts false false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 19).take 7 = ["לא", "קשיא", "הא", "רבי", "אליעזר", "הא", "רבנן"]) ∧
    (plateAccepts false true = false ∧ plateAccepts r false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FrontplateForEatingByRabbiEliezer
