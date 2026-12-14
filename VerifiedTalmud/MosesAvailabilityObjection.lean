import VerifiedTalmud.Catalog
/-! 101b:14–15. Model the proposed distinction between qualification and being occupied. Assume qualification for this test. Suppose both qualify and occupation is the sole impediment. The two flags refer to Phinehas and Moses respectively. -/
namespace Talmud.MosesAvailabilityObjection
open Catalog

def paragraph14 : List String := ["אמר", "רב", "משה", "רבינו", "כהן", "גדול", "וחולק", "בקדשי", "שמים", "היה", "שנאמר", "(ויקרא", "ח,", "כט)", "מאיל", "המלואים", "למשה", "היה", "למנה"]
def paragraph15 : List String := ["מיתיבי", "והלא", "פינחס", "היה", "עמהן", "ואם", "איתא", "לימא", "והלא", "משה", "רבינו", "היה", "עמהן", "דילמא", "שאני", "משה", "דטריד", "בשכינה", "דאמר", "מר", "משה", "בהשכמה", "עלה", "ובהשכמה", "ירד"]

def words : List String := paragraph14 ++ paragraph15
abbrev canAct (qualified occupied : Bool) := qualified && !occupied

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  if p = «moses» then decide ((words.drop 2).take 1 = ["משה"]) else
  if p = «pinchas» then decide ((words.drop 21).take 1 = ["פינחס"]) else
  false

theorem textualCase (occupied : Bool) :
    (inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 2).take 4 = ["משה", "רבינו", "כהן", "גדול"] ∧
     (words.drop 32).take 5 = ["דילמא", "שאני", "משה", "דטריד", "בשכינה"]) ∧
    (canAct true occupied = false ↔ occupied = true) := by
  refine ⟨by decide, ?_⟩
  cases occupied <;> decide

theorem consequence (p m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «moses» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 20).take 4 = ["והלא", "פינחס", "היה", "עמהן"] ∧
     (words.drop 27).take 5 = ["והלא", "משה", "רבינו", "היה", "עמהן"]) ∧
    ((canAct true p = true ∧ canAct true m = false) ↔ (p = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.MosesAvailabilityObjection
