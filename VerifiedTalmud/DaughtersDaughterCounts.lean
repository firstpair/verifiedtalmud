import VerifiedTalmud.Catalog
/-! 14b:4–6. a counts what Rabbi Yose adds. The mishna lists seven counts; Rabbi Yose adds his father’s wife, making eight. The flags mark that she fell to the father for levirate marriage and that the father’s brother died. Rabbi Yoḥanan: she became the father’s wife through levirate marriage. -/
namespace Talmud.DaughtersDaughterCounts
open Catalog

def paragraph4 : List String := ["מתני׳", "הבא", "על", "בת", "בתו", "חייב", "עליה", "משום", "בת", "בתו", "וכלתו", "ואשת", "אחיו", "ואשת", "אחי", "אביו", "ואחות", "אשתו", "ואשת", "איש", "ונדה", "ר'", "יוסי", "אומר", "אם", "עבר", "זקן", "ונשאה", "חייב", "עליה", "משום", "אשת", "אב"]
def paragraph5 : List String := ["וכן", "הבא", "על", "בת", "אשתו", "ועל", "בת", "בתה:"]
def paragraph6 : List String := ["גמ׳", "קתני", "חייב", "עליה", "משום", "אשת", "אב", "מי", "שריא", "ליה", "א\"ר", "יוחנן", "כגון", "שנפלה", "לו", "ליבום"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev counts (base yoseAdds : Nat) : Nat := base + yoseAdds
abbrev fatherWifeApplies (levirate deadFather : Bool) : Bool := levirate && deadFather

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 1 = ["יוסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 52).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 16 = ["חייב", "עליה", "משום", "בת", "בתו", "וכלתו", "ואשת", "אחיו", "ואשת", "אחי", "אביו", "ואחות", "אשתו", "ואשת", "איש", "ונדה"]) ∧
    (counts 7 a = 8 → a = 1) := by
  refine ⟨by decide, ?_⟩
  unfold counts
  omega

theorem consequence (l d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 4 = ["כגון", "שנפלה", "לו", "ליבום"]) ∧
    (fatherWifeApplies l d = true → l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

end Talmud.DaughtersDaughterCounts
