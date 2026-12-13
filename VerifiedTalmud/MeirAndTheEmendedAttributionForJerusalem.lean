import VerifiedTalmud.Catalog
/-! 54a:6–8. To object to Rabbi Yehudah’s proposed attribution using his statement about vows, the correction must be accepted and the contexts must be comparable. Rejecting comparability removes the objection even if the name is changed. In the proposed grammatical distinction the prefix would suffice. Compare that with a test requiring reference to something offered in Jerusalem. On formulas already using the prefix, disagreement occurs exactly when such a reference is absent. -/
namespace Talmud.MeirAndTheEmendedAttributionForJerusalem
open Catalog

def paragraph6 : List String := ["ת\"ש", "דתניא", "אמר", "ר'", "ישמעאל", "בר", "רבי", "יצחק", "אבני", "ירושלים", "שנשרו", "מועלים", "בהם", "דברי", "ר\"מ", "לא", "תימא", "ר\"מ", "אלא", "אימא", "ר'", "יהודה"]
def paragraph7 : List String := ["אי", "ר'", "יהודה", "ירושלים", "מי", "מיקדשא", "והתנן", "כאימרא", "כדירים", "כעצים", "כאישים", "כהיכל", "כמזבח", "כירושלים", "ר'", "יהודה", "אומר", "כל", "האומר", "ירושלים", "לא", "אמר", "כלום"]
def paragraph8 : List String := ["וכי", "תימא", "משום", "דלא", "אמר", "כירושלים", "והתניא", "ר'", "יהודה", "אומר", "כל", "האומר", "כירושלים", "לא", "אמר", "כלום", "עד", "שידור", "בדבר", "הקרב", "בירושלי'"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def conflict (reassign comparable : Bool) := reassign && comparable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 14).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 1 = ["יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 7 = ["לא", "תימא", "ר\"מ", "אלא", "אימא", "ר'", "יהודה"] ∧
     (words.drop 36).take 9 = ["ר'", "יהודה", "אומר", "כל", "האומר", "ירושלים", "לא", "אמר", "כלום"]) ∧
    (conflict true c ≠ conflict false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 4 = ["משום", "דלא", "אמר", "כירושלים"] ∧
     (words.drop 55).take 6 = ["כל", "האומר", "כירושלים", "לא", "אמר", "כלום"] ∧
     (words.drop 61).take 5 = ["עד", "שידור", "בדבר", "הקרב", "בירושלי'"]) ∧
    ((true && p) ≠ true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MeirAndTheEmendedAttributionForJerusalem
