import VerifiedTalmud.Catalog
/-! 71a:3–4. The mishna follows Rabbi Meir (ר״מ), who says one can be flogged and also pay. The flag marks lashes. Rabbi Meir holds one is flogged and pays, but not that one is executed and pays; so slaughtering on Shabbat would exempt him. The flag marks lashes. -/
namespace Talmud.MeirOnLashesAndPayment
open Catalog

def paragraph3 : List String := ["אמרי", "הא", "מני", "ר\"מ", "היא", "דאמר", "לוקה", "ומשלם"]
def paragraph4 : List String := ["אי", "ר\"מ", "אפילו", "טבח", "בשבת", "וכי", "תימא", "לוקה", "ומשלם", "אית", "ליה", "מת", "ומשלם", "לית", "ליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev paysFourfold (p : Person) (lashes death : Bool) : Bool := if p = «rabbi-meir» then !death else !lashes && !death

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 5 = ["ר\"מ", "היא", "דאמר", "לוקה", "ומשלם"]) ∧
    (paysFourfold «rabbi-meir» l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 8 = ["לוקה", "ומשלם", "אית", "ליה", "מת", "ומשלם", "לית", "ליה"]) ∧
    (paysFourfold «rabbi-meir» l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MeirOnLashesAndPayment
