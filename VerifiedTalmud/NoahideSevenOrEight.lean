import VerifiedTalmud.Catalog
/-! 74b:8–9. Take the seven commandments of the next paragraph as the starting count for the question put to Rabbi Ami. Abaye assumes the added duty would be counted separately. Rava answers that the seven include their accessories, so the count need not change. -/
namespace Talmud.NoahideSevenOrEight
open Catalog

def paragraph8 : List String := ["בעו", "מיניה", "מר'", "אמי", "בן", "נח", "מצווה", "על", "קדושת", "השם", "או", "אין", "מצווה", "על", "קדושת", "השם"]
def paragraph9 : List String := ["אמר", "אביי", "ת\"ש", "שבע", "מצות", "נצטוו", "בני", "נח", "ואם", "איתא", "תמני", "הויין", "א\"ל", "רבא", "אינהו", "וכל", "אבזרייהו"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 1 = ["אמי"]) else
  if p = «abaye» then decide ((words.drop 17).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 29).take 1 = ["רבא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 12 = ["בן", "נח", "מצווה", "על", "קדושת", "השם", "או", "אין", "מצווה", "על", "קדושת", "השם"]) ∧
    (n = 7 → n + 1 = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n m : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 5 = ["שבע", "מצות", "נצטוו", "בני", "נח"] ∧
     (words.drop 24).take 4 = ["ואם", "איתא", "תמני", "הויין"] ∧
     (words.drop 30).take 3 = ["אינהו", "וכל", "אבזרייהו"]) ∧
    (n = 7 → m = n + 1 → m ≠ 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NoahideSevenOrEight
