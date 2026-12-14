import VerifiedTalmud.Catalog
/-! 41b:1–3. The smaller amount is included in the larger, so he pays two of the three. The lemma is stated for any two amounts where the first is not larger. The first flag marks a single pair of witnesses who disagree (one says a hundred, the other two hundred), the second Beit Hillel’s view. According to Rabbi Shimon ben Elazar, with two sets everyone agrees the hundred is included; with one set Beit Shammai void the testimony and Beit Hillel include the hundred. -/
namespace Talmud.TwoOrThreeStorehousesOfWheat
open Catalog

def paragraph1 : List String := ["אתא", "לקמיה", "דרב", "יהודה", "אזיל", "אייתי", "תרי", "סהדי", "חד", "אמר", "תרתי", "אוצייתא", "עאל", "וחד", "אמר", "תלת", "אוצייתא", "עאל", "א\"ל", "זיל", "שלים", "תרתי", "מגו", "תלת"]
def paragraph2 : List String := ["אמר", "ליה", "כמאן", "כרבי", "שמעון", "בן", "אלעזר", "דתניא", "אמר", "ר'", "שמעון", "בן", "אלעזר", "לא", "נחלקו", "בית", "שמאי", "ובית", "הלל", "על", "שתי", "כיתי", "עדים", "שאחת", "אומרת", "מנה", "ואחת", "אומרת", "מאתים", "שיש", "בכלל", "מאתים", "מנה"]
def paragraph3 : List String := ["על", "מה", "נחלקו", "על", "כת", "אחת", "שאחד", "אומר", "מנה", "ואחד", "אומר", "מאתים", "שבית", "שמאי", "אומרים", "נחלקה", "עדותן", "ובית", "הלל", "אומרים", "יש", "בכלל", "מאתים", "מנה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev owed (first second : Nat) : Nat := min first second
abbrev testimonyStands (singleSet hillel : Bool) : Bool := !singleSet || hillel

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["דרב", "יהודה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 33).take 4 = ["ר'", "שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 19).take 5 = ["זיל", "שלים", "תרתי", "מגו", "תלת"]) ∧
    (a ≤ b → owed a b = a) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp only [owed]
  omega

theorem consequence (s h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 74).take 7 = ["ובית", "הלל", "אומרים", "יש", "בכלל", "מאתים", "מנה"]) ∧
    (testimonyStands s h = true ↔ (s = false ∨ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.TwoOrThreeStorehousesOfWheat
