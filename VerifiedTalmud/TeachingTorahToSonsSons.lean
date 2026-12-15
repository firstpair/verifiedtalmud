import VerifiedTalmud.Catalog
/-! 30a:6–7. His sons and his sons’ sons, but not his daughters; the flags mark a son, a grandson and a daughter. Rabbi Yehoshua ben Levi (ריב״ל) says that teaching one’s son’s son, generation 2 counting the son as 1, is credited as though he received it from Mount Sinai. -/
namespace Talmud.TeachingTorahToSonsSons
open Catalog

def paragraph6 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "ולמדתם", "אותם", "את", "בניכם", "אין", "לי", "אלא", "בניכם,", "בני", "בניכם", "מנין", "ת\"ל", "והודעתם", "לבניך", "ולבני", "בניך", "א\"כ", "מה", "ת\"ל", "בניכם", "בניכם", "ולא", "בנותיכם"]
def paragraph7 : List String := ["אמר", "ריב\"ל", "כל", "המלמד", "את", "בן", "בנו", "תורה", "מעלה", "עליו", "הכתוב", "כאילו", "קבלה", "מהר", "סיני", "שנאמר", "והודעתם", "לבניך", "ולבני", "בניך", "וסמיך", "ליה", "יום", "אשר", "עמדת", "לפני", "ה'", "אלהיך", "בחורב", "(דברים", "ד,", "י)"]

def words : List String := paragraph6 ++ paragraph7
abbrev obligated (son grandson daughter : Bool) : Bool := (son || grandson) && !daughter
abbrev creditAsSinai (generation : Nat) : Bool := decide (generation = 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 30).take 1 = ["ריב\"ל"]) else
  false

theorem textualCase (s g : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 3 = ["בניכם", "ולא", "בנותיכם"]) ∧
    (obligated true false false = true ∧ obligated false true false = true ∧ obligated s g true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 40).take 4 = ["כאילו", "קבלה", "מהר", "סיני"]) ∧
    (creditAsSinai 2 = true ∧ creditAsSinai 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeachingTorahToSonsSons
