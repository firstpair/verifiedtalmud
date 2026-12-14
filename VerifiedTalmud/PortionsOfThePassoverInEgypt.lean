import VerifiedTalmud.Catalog
/-! 96a:4–5. Perhaps they roasted them on spits and burned nothing, so no altar was needed. The flags mark burning the portions and roasting them on spits. The blood was placed on one lintel and two doorposts, which served as three altars and nothing more. -/
namespace Talmud.PortionsOfThePassoverInEgypt
open Catalog

def paragraph4 : List String := ["בעי", "רבי", "זירא", "אימורי", "פסח", "מצרים", "היכא", "אקטרינהו", "א\"ל", "אביי", "ומאן", "לימא", "לן", "דלא", "שויסקי", "עבוד"]
def paragraph5 : List String := ["ועוד", "הא", "תנא", "רב", "יוסף", "ג'", "מזבחות", "היו", "שם", "על", "המשקוף", "ועל", "שתי", "המזוזות", "ותו", "מידי", "אחרינא", "לא", "הוה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev needsAltar (portionsBurned roastedOnSpits : Bool) : Bool := portionsBurned && !roastedOnSpits
abbrev altarsInEgypt (lintels doorposts : Nat) : Nat := lintels + doorposts

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 19).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 6 = ["ומאן", "לימא", "לן", "דלא", "שויסקי", "עבוד"]) ∧
    (needsAltar b true = false ∧ needsAltar true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (d : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 25).take 5 = ["על", "המשקוף", "ועל", "שתי", "המזוזות"]) ∧
    (altarsInEgypt 1 2 = 3 ∧ (altarsInEgypt 1 d = 3 → d = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold altarsInEgypt
  omega

end Talmud.PortionsOfThePassoverInEgypt
