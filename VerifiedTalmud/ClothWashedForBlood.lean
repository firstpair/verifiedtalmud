import VerifiedTalmud.Catalog
/-! 10a:12–13. The flags record that the cloth was soaked and washed and that drops of blood were then found. Rabban Gamliel son of Rabbi sends the husband back to his wife. Huna Mar son of Rava of Parzakya, who has no catalog entry, asks Rav Ashi whether to do likewise; the answer lies in the next paragraph and is not modeled. Without washing, this test does not refute the claim. -/
namespace Talmud.ClothWashedForBlood
open Catalog

def paragraph12 : List String := ["ההוא", "דאתא", "לקמיה", "דרבן", "גמליאל", "בר", "רבי", "אמר", "ליה", "רבי", "בעלתי", "ולא", "מצאתי", "דם", "אמרה", "לו", "רבי", "בתולה", "הייתי", "אמר", "להם", "הביאו", "לי", "אותו", "סודר", "הביאו", "לו", "הסודר", "ושראו", "במים", "וכבסו", "ומצא", "עליו", "כמה", "טיפי", "דמים", "אמר", "לו", "לך", "זכה", "במקחך"]
def paragraph13 : List String := ["אמר", "ליה", "הונא", "מר", "בריה", "דרבא", "מפרזקיא", "לרב", "אשי", "אנן", "נמי", "נעביד", "הכי", "אמר", "ליה"]

def words : List String := paragraph12 ++ paragraph13
abbrev husbandClaimStands (washed bloodFound : Bool) : Bool := !(washed && bloodFound)

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel-b-rabbi-(iii)» then decide ((words.drop 2).take 5 = ["לקמיה", "דרבן", "גמליאל", "בר", "רבי"]) else
  if p = «rav-ashi» then decide ((words.drop 48).take 4 = ["לרב", "אשי", "אנן", "נמי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 8 = ["ושראו", "במים", "וכבסו", "ומצא", "עליו", "כמה", "טיפי", "דמים"] ∧
     (words.drop 38).take 3 = ["לך", "זכה", "במקחך"]) ∧
    (husbandClaimStands true b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabban-gamliel-b-rabbi-(iii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 50).take 4 = ["אנן", "נמי", "נעביד", "הכי"]) ∧
    (husbandClaimStands false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ClothWashedForBlood
