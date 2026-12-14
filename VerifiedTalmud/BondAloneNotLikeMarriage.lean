import VerifiedTalmud.Catalog
/-! 18b:11–12. The flags mark an existing levirate bond and the view that a bond is like marriage. Only with both does the newborn find her already like his brother’s wife. Count the bond and a levirate betrothal as one each. Rabbi Shimon is unsure even about the stronger pair, so the bond alone, which is weaker, cannot be certain for him. -/
namespace Talmud.BondAloneNotLikeMarriage
open Catalog

def paragraph11 : List String := ["בשלמא", "יבם", "ואח\"כ", "נולד", "כי", "אשכחה", "בהתירא", "אשכחה", "אלא", "נולד", "ואח\"כ", "יבם", "מאי", "טעמא", "קסבר", "יש", "זיקה", "וזיקה", "ככנוסה", "דמיא"]
def paragraph12 : List String := ["מתקיף", "לה", "רב", "יוסף", "השתא", "זיקה", "ומאמר", "מספקא", "ליה", "לר\"ש", "אי", "ככנוסה", "דמיא", "אי", "לאו", "ככנוסה", "דמיא", "זיקה", "לחודה", "מיבעיא"]

def words : List String := paragraph11 ++ paragraph12
abbrev likeMarried (bondExists bondCounts : Bool) := bondExists && bondCounts
abbrev bindingStrength (bond betrothal : Nat) : Nat := bond + betrothal

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 4 = ["מתקיף", "לה", "רב", "יוסף"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 6 = ["קסבר", "יש", "זיקה", "וזיקה", "ככנוסה", "דמיא"]) ∧
    (likeMarried b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence (bond betrothal : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 5 = ["השתא", "זיקה", "ומאמר", "מספקא", "ליה"]) ∧
    (bond = 1 → betrothal = 1 → bindingStrength bond 0 < bindingStrength bond betrothal) := by
  refine ⟨by decide, ?_⟩
  unfold bindingStrength
  omega

end Talmud.BondAloneNotLikeMarriage
