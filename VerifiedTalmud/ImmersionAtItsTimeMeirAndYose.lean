import VerifiedTalmud.Catalog
/-! 8a:9–10. Rabbi Meir holds immersion at its time is a mitzva, Rabbi Yosei does not; the flag selects Rabbi Meir’s view. The next paragraph challenges this from a baraita in which Rabbi Yosei lets one with God’s name on his skin immerse normally. Rabbi Meir; anyone the model marks as holding it is he. -/
namespace Talmud.ImmersionAtItsTimeMeirAndYose
open Catalog

def paragraph9 : List String := ["והכא", "בהא", "קמיפלגי", "ר\"מ", "סבר", "אמרינן", "טבילה", "בזמנה", "מצוה", "ורבי", "יוסי", "סבר", "לא", "אמרינן", "טבילה", "בזמנה", "מצוה"]
def paragraph10 : List String := ["וסבר", "רבי", "יוסי", "לא", "אמרינן", "טבילה", "בזמנה", "מצוה", "והתניא", "הרי", "שהיה", "שם", "כתוב", "על", "בשרו", "הרי", "זה", "לא", "ירחץ", "ולא", "יסוך", "ולא", "יעמוד", "במקום", "הטנופת", "נזדמנה", "לו", "טבילה", "של", "מצוה", "כורך", "עליו", "גמי", "וטובל", "רבי", "יוסי", "אומר", "יורד", "וטובל", "כדרכו", "ובלבד", "שלא", "ישפשף"]

def words : List String := paragraph9 ++ paragraph10
abbrev mitzva (meirView : Bool) : Bool := meirView
abbrev holdsMitzva (p : Person) : Bool := decide (p = «rabbi-meir»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["ר\"מ", "סבר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 3 = ["ורבי", "יוסי", "סבר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 6 = ["טבילה", "בזמנה", "מצוה", "ורבי", "יוסי", "סבר"]) ∧
    (mitzva true = true ∧ mitzva false = false ∧ mitzva m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 3 = ["ר\"מ", "סבר", "אמרינן"]) ∧
    (∀ p : Person, holdsMitzva p = true → p = «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ImmersionAtItsTimeMeirAndYose
