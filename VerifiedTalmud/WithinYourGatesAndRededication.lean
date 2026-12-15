import VerifiedTalmud.Catalog
/-! 15b:8. Use distinct natural numbers for offering types. Transfer only the prohibition on changing the original purpose, here the mother’s designation. Escaping this restriction makes no assertion of permission under other rules. -/
namespace Talmud.WithinYourGatesAndRededication
open Catalog

def words : List String := ["בעא", "מיניה", "רבינא", "מרב", "ששת", "מהו", "שמתפיסן", "לכל", "זבח", "שירצה", "א\"ל", "אין", "מתפיסן", "מאי", "טעמא", "אמר", "ליה", "גמר", "בשעריך", "בשעריך", "מבכור", "מה", "בכור", "אין", "מתפיסן", "לכל", "זבח", "שירצה", "דכתיב", "(ויקרא", "כז,", "כו)", "אך", "בכור", "אשר", "יבוכר", "לה'", "בבהמה", "וגו'", "לא", "יקדיש", "איש", "אותו", "אף", "הני", "אין", "מתפיסן", "לכל", "זבח", "שירצה"]

abbrev changesPurpose (original requested : Nat) := decide (original ≠ requested)
abbrev barredByAnalogy (a b : Nat) := changesPurpose a b

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["מרב", "ששת"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 0).take 5 = ["בעא", "מיניה", "רבינא", "מרב", "ששת"] ∧
     (words.drop 17).take 4 = ["גמר", "בשעריך", "בשעריך", "מבכור"] ∧
     (words.drop 43).take 7 = ["אף", "הני", "אין", "מתפיסן", "לכל", "זבח", "שירצה"]) ∧
    (barredByAnalogy a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  simp [barredByAnalogy, changesPurpose]

theorem consequence (a b c : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 21).take 7 = ["מה", "בכור", "אין", "מתפיסן", "לכל", "זבח", "שירצה"] ∧
     (words.drop 43).take 7 = ["אף", "הני", "אין", "מתפיסן", "לכל", "זבח", "שירצה"]) ∧
    (barredByAnalogy a b = false → barredByAnalogy a c = false → b = c) := by
  refine ⟨by decide, ?_⟩
  simp [barredByAnalogy, changesPurpose]; omega

end Talmud.WithinYourGatesAndRededication
