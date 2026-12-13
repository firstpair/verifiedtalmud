import VerifiedTalmud.Catalog
/-! 17a:4–6. In Rabbi Yoḥanan’s challenge to Reish Lakish, the text expressly excludes counting and an offering. Two verdicts can agree on those exclusions and still differ about the unstated penalty. Even granting equal treatment for shaving and the contrast about counting the seventh day, equality of penalties is not a logical consequence of those facts alone. -/
namespace Talmud.YohananAndTheOmittedPenalty
open Catalog

def paragraph4 : List String := ["איתיביה", "ר'", "יוחנן", "לר\"ל", "מי", "שנזר", "והוא", "בבית", "הקברות", "אפילו", "היה", "שם", "שלשים", "יום", "אין", "עולין", "לו", "מן", "המנין", "ואינו", "מביא", "קרבן", "טומאה", "קרבן", "טומאה", "הוא", "דלא", "מייתי", "הא", "מילקי", "לקי", "עליה"]
def paragraph5 : List String := ["בדין", "הוא", "דליתני", "אינו", "לוקה", "אלא", "משום", "דקא", "בעי", "למיתנא", "סיפא", "יצא", "ונכנס", "עולה", "לו", "מן", "המנין", "ומביא", "קרבן", "טומאה", "תנא", "רישא", "אינו", "מביא", "קרבן", "טומאה"]
def paragraph6 : List String := ["ת\"ש", "אין", "בין", "טמא", "שנזר", "לנזיר", "טהור", "שנטמא", "אלא", "שטמא", "שנזר", "שביעי", "שלו", "עולה", "לו", "מן", "המנין", "ונזיר", "טהור", "שנטמא", "אין", "שביעי", "שלו", "עולה", "לו", "מן", "המנין", "הא", "למלקות", "זה", "וזה", "שוין", "א\"ל", "לא", "לתגלחת", "זה", "וזה", "שוין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
structure Verdict where
  offering : Bool
  counted : Bool
  penalty : Bool
  shave : Bool
def initial (v : Verdict) := v.offering = false ∧ v.counted = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["לר\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 9).take 14 = ["אפילו", "היה", "שם", "שלשים", "יום", "אין", "עולין", "לו", "מן", "המנין", "ואינו", "מביא", "קרבן", "טומאה"] ∧
     (words.drop 32).take 5 = ["בדין", "הוא", "דליתני", "אינו", "לוקה"]) ∧
    (∃ a b, initial a ∧ initial b ∧ a.penalty ≠ b.penalty) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨false,false,true,false⟩,⟨false,false,false,false⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide⟩

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 85).take 5 = ["הא", "למלקות", "זה", "וזה", "שוין"] ∧
     (words.drop 91).take 5 = ["לא", "לתגלחת", "זה", "וזה", "שוין"]) ∧
    (∃ a b : Verdict, a.counted ≠ b.counted ∧ a.shave = b.shave ∧ a.penalty ≠ b.penalty) := by
  refine ⟨by decide, ?_⟩
  exact ⟨⟨false,true,true,false⟩,⟨false,false,false,false⟩,by decide,rfl,by decide⟩

end Talmud.YohananAndTheOmittedPenalty
