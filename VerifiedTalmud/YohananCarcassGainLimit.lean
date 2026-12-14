import VerifiedTalmud.Catalog
/-! 34b:5–8. Compare the proposed half of each asset with retaining the live animal alone. Double both amounts to avoid fractional units. Take four zuz to the sela. The proposed division would give the owner of a twenty-zuz animal fifteen extra zuz in the first case and five in the second. These are the outcomes challenged by the passage. -/
namespace Talmud.YohananCarcassGainLimit
open Catalog

def paragraph5 : List String := ["אלא", "א\"ר", "יוחנן", "שבח", "נבילה", "איכא", "בינייהו", "דמ\"ס", "דניזק", "הוי", "ומ\"ס", "פלגא"]
def paragraph6 : List String := ["והיינו", "דקא", "קשיא", "ליה", "לר\"י", "השתא", "דאמרת", "חס", "רחמנא", "עילויה", "דמזיק", "דשקיל", "בשבחא", "יכול", "שור", "שוה", "חמש", "סלעים", "שנגח", "שור", "שוה", "מנה", "והנבילה", "יפה", "חמשים", "זוז", "זה", "נוטל", "חצי", "החי", "וחצי", "המת", "וזה", "נוטל", "חצי", "החי", "וחצי", "המת"]
def paragraph7 : List String := ["אמרת", "היכן", "מצינו", "מזיק", "נשכר", "שזה", "נשכר", "ואומר", "(שמות", "כא,", "לו)", "שלם", "ישלם", "בעלים", "משלמין", "ואין", "בעלים", "נוטלין"]
def paragraph8 : List String := ["מאי", "ואומר", "וכי", "תימא", "הני", "מילי", "היכא", "דאיכא", "פסידא", "לניזק", "אבל", "היכא", "דליכא", "פסידא", "לניזק", "כגון", "שור", "שוה", "חמש", "סלעים", "שנגח", "שור", "שוה", "חמש", "סלעים", "והנבילה", "יפה", "שלשים", "זוז", "שקיל", "נמי", "מזיק", "בשבחא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def doubledAward (live carcass : Nat) := live + carcass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (live dead : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 7 = ["אלא", "א\"ר", "יוחנן", "שבח", "נבילה", "איכא", "בינייהו"] ∧
     (words.drop 38).take 6 = ["זה", "נוטל", "חצי", "החי", "וחצי", "המת"] ∧
     (words.drop 51).take 4 = ["היכן", "מצינו", "מזיק", "נשכר"]) ∧
    (2*live < doubledAward live dead ↔ live < dead) := by
  refine ⟨by decide, ?_⟩
  unfold doubledAward
  omega

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 12 = ["שור", "שוה", "חמש", "סלעים", "שנגח", "שור", "שוה", "מנה", "והנבילה", "יפה", "חמשים", "זוז"] ∧
     (words.drop 93).take 4 = ["והנבילה", "יפה", "שלשים", "זוז"]) ∧
    (doubledAward (5*4) 50 = 2*(20+15) ∧ doubledAward (5*4) 30 = 2*(20+5)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananCarcassGainLimit
