import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 88a:6–7. The count is of people present for the redemption. Count the witnesses needed for the warning and the fewest needed for the drinking. -/
namespace Talmud.TenForRedemption
open Catalog

def paragraph6 : List String := ["הקדשות", "בפלוגתא", "דרבי", "אליעזר", "בן", "יעקב", "ורבנן", "דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "אפילו", "צינורא", "של", "הקדש", "צריכה", "עשרה", "בני", "אדם", "לפדותה"]
def paragraph7 : List String := ["ריבות", "זה", "השקאת", "סוטה", "ועריפת", "העגלה", "וטהרת", "מצורע", "השקאת", "סוטה", "בפלוגתא", "דרבי", "אליעזר", "ור'", "יהושע", "דתנן", "המקנא", "לאשתו", "ר\"א", "אומר", "מקנא", "על", "פי", "שנים", "ומשקה", "על", "פי", "עד", "אחד", "או", "על", "פי", "עצמו"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 33).take 3 = ["דרבי", "אליעזר", "ור'"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 36).take 2 = ["יהושע", "דתנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-sanhedrin-88a» then decide ((paragraph6.drop 8).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase (n m : Nat) :
    (participant «eliezer-ben-yaakov-sanhedrin-88a» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 17).take 5 = ["צריכה", "עשרה", "בני", "אדם", "לפדותה"]) ∧
    (n = 10 → m < n → m ≤ 9)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w d : Nat) :
    (participant «eliezer-ben-yaakov-sanhedrin-88a» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 42).take 13 = ["מקנא", "על", "פי", "שנים", "ומשקה", "על", "פי", "עד", "אחד", "או", "על", "פי", "עצמו"]) ∧
    (w = 2 → d = 1 → w - d = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenForRedemption
