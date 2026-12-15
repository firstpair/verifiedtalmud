import VerifiedTalmud.Catalog
/-! 61b:9–10. The first flag says we follow the Sages, the second that the animal is the last one, with which atonement was completed. For the first Tannaim all of them defile; for the Sages only the last. The number counts the pairs of goats brought. Rav Naḥman retorts to Rava that the High Priest does not send away his whole flock; the model reads the retort as: one goat is sent away however many pairs were brought. -/
namespace Talmud.HowManyGoatsSentAway
open Catalog

def paragraph9 : List String := ["תנן", "התם", "וכולן", "מטמאים", "בגדים", "ונשרפין", "אבית", "הדשן", "דברי", "ר\"א", "ור'", "שמעון", "וחכמים", "אומרים", "אין", "מטמאין", "בגדים", "ואין", "נשרפין", "אבית", "הדשן", "אלא", "האחרון", "הואיל", "וגמר", "בו", "כפרה"]
def paragraph10 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "כמה", "שעירים", "משלח", "א\"ל", "וכי", "עדרו", "משלח", "אמר", "לו"]

def words : List String := paragraph9 ++ paragraph10
abbrev defilesGarments (sagesView isLast : Bool) : Bool := !sagesView || isLast
abbrev sentAway (pairsBrought : Nat) : Nat := if pairsBrought = 0 then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 27).take 3 = ["בעא", "מיניה", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 30).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 6 = ["אלא", "האחרון", "הואיל", "וגמר", "בו", "כפרה"]) ∧
    (defilesGarments true l = l ∧ defilesGarments false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 36).take 3 = ["וכי", "עדרו", "משלח"]) ∧
    (sentAway (n + 1) = 1) := by
  refine ⟨by decide, ?_⟩
  simp [sentAway]

end Talmud.HowManyGoatsSentAway
