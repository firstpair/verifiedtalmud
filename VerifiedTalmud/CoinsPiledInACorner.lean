import VerifiedTalmud.Catalog
/-! 13a:5–6. Kind 1 is a bill of divorce, kind 2 a bill of manumission and kind 3 a sum of one hundred dinars. Only when the coins were piled up and lying in a corner. -/
namespace Talmud.CoinsPiledInACorner
open Catalog

def paragraph5 : List String := ["מתני׳", "האומר", "תנו", "גט", "זה", "לאשתי", "שטר", "שחרור", "זה", "לעבדי", "ומת", "לא", "יתנו", "לאחר", "מיתה", "תנו", "מנה", "לאיש", "פלוני", "ומת", "יתנו", "לאחר", "מיתה:"]
def paragraph6 : List String := ["גמ׳", "אמר", "רב", "יצחק", "בר", "שמואל", "בר", "מרתא", "משמיה", "דרב", "והוא", "שצבורין", "ומונחין", "בקרן", "זוית"]

def words : List String := paragraph5 ++ paragraph6
abbrev givenAfterDeath (kind : Nat) (piledInCorner : Bool) := kind == 3 && piledInCorner

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-shmuel-b-marta» then decide ((words.drop 26).take 5 = ["יצחק", "בר", "שמואל", "בר", "מרתא"]) else
  if p = «rav» then decide ((words.drop 31).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 11 = ["לא", "יתנו", "לאחר", "מיתה", "תנו", "מנה", "לאיש", "פלוני", "ומת", "יתנו", "לאחר"]) ∧
    (givenAfterDeath 1 c = false ∧ givenAfterDeath 2 c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yitzhak-b-shmuel-b-marta» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 5 = ["והוא", "שצבורין", "ומונחין", "בקרן", "זוית"]) ∧
    (givenAfterDeath 3 c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoinsPiledInACorner
