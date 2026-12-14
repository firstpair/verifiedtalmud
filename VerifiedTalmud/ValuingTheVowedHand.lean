import VerifiedTalmud.Catalog
/-! 19b:14–16. The flags record that the hand is severed and that Rava’s method is used. In damages the man has lost value; the man who vows is whole. He pays the difference between the price of a slave who works with two hands and one who works with one. -/
namespace Talmud.ValuingTheVowedHand
open Catalog

def paragraph14 : List String := ["גמ׳", "היכי", "שיימינן", "ליה", "אמר", "רבא", "אומדין", "אותו", "אומד", "של", "נזקין"]
def paragraph15 : List String := ["א\"ל", "אביי", "מי", "דמי", "התם", "גברא", "זילא", "הוא", "הכא", "גברא", "שביח", "הוא"]
def paragraph16 : List String := ["אמר", "אביי", "אומדין", "כמה", "אדם", "רוצה", "ליתן", "בעבד", "העושה", "מלאכה", "בידו", "אחת", "לעושה", "בשתי", "ידיו", "ידו", "אחת", "מאי", "ניהו", "ואידך", "פסיקא", "היינו", "הך", "אלא", "ידו", "מוכתבת", "לרבו", "ראשון"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fitsDamages (handSevered ravaMethod : Bool) := ravaMethod && handSevered
abbrev reduction (twoHands oneHand : Nat) : Nat := twoHands - oneHand

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 3 = ["אמר", "רבא", "אומדין"]) else
  if p = «abaye» then decide ((words.drop 23).take 3 = ["אמר", "אביי", "אומדין"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 8 = ["התם", "גברא", "זילא", "הוא", "הכא", "גברא", "שביח", "הוא"]) ∧
    (fitsDamages false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t o : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 8 = ["בעבד", "העושה", "מלאכה", "בידו", "אחת", "לעושה", "בשתי", "ידיו"]) ∧
    (o ≤ t → reduction t o + o = t) := by
  refine ⟨by decide, ?_⟩
  unfold reduction
  omega

end Talmud.ValuingTheVowedHand
