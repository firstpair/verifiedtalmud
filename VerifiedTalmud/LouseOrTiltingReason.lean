import VerifiedTalmud.Catalog
/-! 12a:5–6. A true flag means the concern is killing a louse, following Rabbi Eliezer. A false flag means the concern is tilting the lamp. The baraita quoted next mentions lamplight for both acts. The model compares the two proposed reasons only. -/
namespace Talmud.LouseOrTiltingReason
open Catalog

def paragraph5 : List String := ["לא", ".", "יפלה", "את", "כליו", "כו':", "איבעיא", "להו", "לא", "יפלה", "את", "כליו", "ביום", "שמא", "יהרוג", "ורבי", "אליעזר", "היא", "דתניא", "אמר", "רבי", "אליעזר", "ההורג", "כינה", "בשבת", "כאילו", "הורג", "גמל", "ולא", "יקרא", "לאור", "הנר", "שמא", "יטה", "או", "דילמא", "תרוייהו", "שמא", "יטה"]
def paragraph6 : List String := ["ת\"ש", "אין", "פולין", "ואין", "קורין", "לאור", "הנר", "מי", "אלימא", "ממתניתין"]

def words : List String := paragraph5 ++ paragraph6
abbrev forbiddenByDay (reasonIsKilling : Bool) := reasonIsKilling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 19).take 3 = ["אמר", "רבי", "אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 5 = ["שמא", "יהרוג", "ורבי", "אליעזר", "היא"] ∧
     (words.drop 22).take 6 = ["ההורג", "כינה", "בשבת", "כאילו", "הורג", "גמל"]) ∧
    (forbiddenByDay r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 34).take 5 = ["או", "דילמא", "תרוייהו", "שמא", "יטה"] ∧
     (words.drop 40).take 6 = ["אין", "פולין", "ואין", "קורין", "לאור", "הנר"]) ∧
    (forbiddenByDay a ≠ forbiddenByDay b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LouseOrTiltingReason
