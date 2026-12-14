import VerifiedTalmud.Catalog
/-! 26a:6–7. The first flag marks the first Jubilee after the consecration and the second Rabbi Eliezer’s view. In the first Jubilee the field is still an ancestral field and can be redeemed. For Rabbi Yehuda and Rabbi Shimon the field goes to the priests, so the verse expresses Rabbi Eliezer’s view that it is not redeemed in the second Jubilee. -/
namespace Talmud.FieldInTheSecondJubilee
open Catalog

def paragraph6 : List String := ["אימת", "אילימא", "ביובל", "ראשון", "אמאי", "אינה", "נגאלת", "שדה", "אחוזה", "נמי", "הויא", "אלא", "פשיטא", "ביובל", "שני"]
def paragraph7 : List String := ["ולמאן", "אילימא", "לרבי", "יהודה", "ור\"ש", "לכהנים", "נפקא", "אלא", "לאו", "ר'", "אליעזר", "ושמע", "מינה", "טעמא", "דר'", "אליעזר", "מהכא"]

def words : List String := paragraph6 ++ paragraph7
abbrev redeemable (firstJubilee eliezer : Bool) := firstJubilee || !eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 18).take 1 = ["יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 1 = ["אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 6 = ["אילימא", "ביובל", "ראשון", "אמאי", "אינה", "נגאלת"]) ∧
    (redeemable true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 6 = ["לכהנים", "נפקא", "אלא", "לאו", "ר'", "אליעזר"]) ∧
    (redeemable false e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FieldInTheSecondJubilee
