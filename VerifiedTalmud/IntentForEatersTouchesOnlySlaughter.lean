import VerifiedTalmud.Catalog
/-! 62b:13–14. Intent for another purpose disqualifies in all four rites, while intent concerning those who will eat it applies only at slaughter. The flag marks intent about the offering’s purpose; the model counts rites. Rav Ashi says the disqualification lying in the offering itself and the impossibility of isolating the prohibition are one reason. The model holds the two flags equal for Rav Ashi. -/
namespace Talmud.IntentForEatersTouchesOnlySlaughter
open Catalog

def paragraph13 : List String := ["לשמו", "ושלא", "לשמו", "ישנו", "בד'", "עבודות", "לאוכליו", "ושלא", "לאוכליו", "אינו", "בארבע", "עבודות", "לשמו", "ושלא", "לשמו", "ישנו", "בציבור", "כביחיד", "לאוכליו", "ושלא", "לאוכליו", "אינו", "בציבור", "כביחיד"]
def paragraph14 : List String := ["רב", "אשי", "אמר", "פסולו", "בגופו", "וא\"א", "לברר", "איסורו", "חדא", "מילתא", "היא", "דמה", "טעם", "אמר", "פסולו", "בגופו", "משום", "דא\"א", "לברר", "איסורו"]

def words : List String := paragraph13 ++ paragraph14
abbrev ritesAffected (forItself : Bool) : Nat := if forItself then 4 else 1
abbrev oneReason (p : Person) (inBody unidentifiable : Bool) : Bool := decide (p = «rav-ashi») && (inBody == unidentifiable)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 24).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 6 = ["לאוכליו", "ושלא", "לאוכליו", "אינו", "בארבע", "עבודות"]) ∧
    (ritesAffected true = 4 ∧ ritesAffected false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 24).take 11 = ["רב", "אשי", "אמר", "פסולו", "בגופו", "וא\"א", "לברר", "איסורו", "חדא", "מילתא", "היא"]) ∧
    (oneReason «rav-ashi» b b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.IntentForEatersTouchesOnlySlaughter
