import VerifiedTalmud.Catalog
/-! 32a:5–6. The first flag chooses Rabbi Meir’s view, the second that the minority is common. Rabbi Meir is concerned for a common minority; the objection asks whether he is concerned for an uncommon one. Rabbi Meir is named only by abbreviation here and is not linked. Rabbi Yosei, Rabbi and Rav Yosef each report an incident in which a baby girl was immersed before her mother. So the minority is common, and concern follows Rabbi Meir’s view. -/
namespace Talmud.ImmersedBeforeHerMother
open Catalog

def paragraph5 : List String := ["אימר", "דשמעת", "ליה", "לר\"מ", "מיעוטא", "דשכיח", "אבל", "מיעוטא", "דלא", "שכיח", "מי", "שמעת", "ליה"]
def paragraph6 : List String := ["הא", "נמי", "מיעוטא", "דשכיח", "הוא", "דתניא", "א\"ר", "יוסי", "מעשה", "בעין", "בול", "והטבילוה", "קודם", "לאמה", "ואמר", "רבי", "מעשה", "בבית", "שערים", "והטבילוה", "קודם", "לאמה", "וא\"ר", "יוסף", "מעשה", "בפומבדיתא", "והטבילוה", "קודם", "לאמה"]

def words : List String := paragraph5 ++ paragraph6
abbrev concerned (meirView commonMinority : Bool) := meirView && commonMinority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 20).take 4 = ["יוסי", "מעשה", "בעין", "בול"]) else
  if p = «rabi» then decide ((words.drop 27).take 3 = ["ואמר", "רבי", "מעשה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 36).take 3 = ["יוסף", "מעשה", "בפומבדיתא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 2 = ["מיעוטא", "דשכיח"]) ∧
    (concerned true true = true ∧ concerned true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 24).take 3 = ["והטבילוה", "קודם", "לאמה"]) ∧
    (concerned m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ImmersedBeforeHerMother
