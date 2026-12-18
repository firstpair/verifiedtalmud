import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 51b:5-7. Ulla’s replacement message to Yalta appeals to the blessing of the whole supply.
MODEL: Model Yalta’s receipt from the original cup or a different cup drawn from the same supply. Compare a strict cup-specific test with Ulla’s message without assuming Yalta accepts it.
-/
namespace Talmud.YaltaReplacementCup
open Catalog

def test (v w : Person) (r o c : Prop) := v=«ulla» ∧ w=«yalta» ∧ (o ∨ r ∧ c)

def attribution5 : List String := ["עולא", "אקלע", "לבי", "רב", "נחמן", "כריך", "ריפתא", "בריך", "ברכת", "מזונא", "יהב", "ליה", "כסא", "דברכתא", "לרב", "נחמן", "אמר", "ליה", "רב", "נחמן", "לישדר", "מר", "כסא", "דברכתא", "לילתא", "אמר", "ליה", "הכי", "אמר", "רבי", "יוחנן", "אין", "פרי", "בטנה", "של", "אשה", "מתברך", "אלא", "מפרי", "בטנו", "של", "איש", "שנאמר", "(דברים", "ז,", "יג)", "וברך", "פרי", "בטנך", "פרי", "בטנה", "לא", "נאמר", "אלא", "פרי", "בטנך"]
def attribution6 : List String := ["תניא", "נמי", "הכי", "רבי", "נתן", "אומר", "מנין", "שאין", "פרי", "בטנה", "של", "אשה", "מתברך", "אלא", "מפרי", "בטנו", "של", "איש", "שנאמר", "וברך", "פרי", "בטנך", "פרי", "בטנה", "לא", "נאמר", "אלא", "פרי", "בטנך"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution5.drop 2).take 3 = ["לבי", "רב", "נחמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 27).take 4 = ["הכי", "אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-natan-habavli» then decide ((attribution6.drop 3).take 3 = ["רבי", "נתן", "אומר"]) else
  false

theorem criterion (o c : Prop) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-natan-habavli» = true) ∧
    (test «ulla» «yalta» True o c ∧ ¬test «ulla» «yalta» False o c ↔ c ∧ ¬o) := by
  refine ⟨by decide, ?_⟩
  simp [test,«ulla»,«yalta»] at * <;> grind

theorem boundary (r o c : Prop) (q : test «ulla» «yalta» r o c) :
    (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-natan-habavli» = true) ∧
    (test «ulla» «yalta» r c o ↔ r ∨ c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«ulla»,«yalta»] at * <;> grind

end Talmud.YaltaReplacementCup
