import VerifiedTalmud.Catalog
/-! 59b:11–12. In Rabbi Yoḥanan’s reading, compare only one and two doubts. True marks the stringent position. Use the second speaker as the nonstringent branch for these two cases only. Agreement at two does not carry over. -/
namespace Talmud.YohananDoubleDoubt
open Catalog

def paragraph11 : List String := ["ואדמיפלגי", "בחד", "ספק", "להודיעך", "כחו", "דר'", "יוסי", "ליפלגו", "בספק", "ספקא", "להודיעך", "כחו", "דר'", "מאיר", "כח", "דהיתרא", "עדיף", "ליה"]
def paragraph12 : List String := ["ור'", "יוחנן", "אמר", "כי", "קאמר", "רבי", "מאיר", "בחד", "ספקא", "אבל", "בספק", "ספקא", "לא", "אמר", "אם", "כן", "ליתני", "ר\"מ", "ור'", "יוסי", "מטהרין", "אין", "הכי", "נמי", "ואיידי", "דסליק", "מרבי", "יוסי", "פתח", "בדרבי", "יוסי"]

def words : List String := paragraph11 ++ paragraph12
def stringent (p : Person) (n : Nat) := p = «rabbi-meir» ∧ n = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["מאיר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 21).take 6 = ["כי", "קאמר", "רבי", "מאיר", "בחד", "ספקא"] ∧
     (words.drop 27).take 5 = ["אבל", "בספק", "ספקא", "לא", "אמר"]) ∧
    (1 ≤ n → n ≤ 2 → (stringent «rabbi-meir» n ↔ ¬ stringent «rabbi-meir» (3-n))) := by
  refine ⟨by decide, ?_⟩
  simp [stringent]
  omega

theorem consequence (p : Person) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 2 = ["בחד", "ספקא"] ∧
     (words.drop 35).take 4 = ["ר\"מ", "ור'", "יוסי", "מטהרין"]) ∧
    (p ≠ «rabbi-meir» → ((stringent p 2 ↔ stringent «rabbi-meir» 2) ∧ ¬ (stringent p 1 ↔ stringent «rabbi-meir» 1))) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [stringent,h]

end Talmud.YohananDoubleDoubt
