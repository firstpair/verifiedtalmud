import VerifiedTalmud.Catalog
/-! 104b:11–12. Ayin is the sixteenth letter and pe the seventeenth. The verse reverses the alphabet, as the spies put the mouth before the eye. The first flag selects Rav’s reading, the others whether a person is a judge or a teacher of children. Rav says judges, Shmuel teachers of children. -/
namespace Talmud.SpiesSpokeBeforeTheySaw
open Catalog

def paragraph11 : List String := ["(איכה", "ב,", "טז)", "פצו", "עליך", "פיהם", "אמר", "רבא", "אמר", "רבי", "יוחנן", "בשביל", "מה", "הקדים", "פ\"א", "לעי\"ן", "בשביל", "מרגלים", "שאמרו", "בפיהם", "מה", "שלא", "ראו", "בעיניהם"]
def paragraph12 : List String := ["(תהלים", "יד,", "ד)", "אוכלי", "עמי", "אכלו", "לחם", "ה'", "לא", "קראו", "אמר", "רבא", "אמר", "ר'", "יוחנן", "כל", "האוכל", "מלחמן", "של", "ישראל", "טועם", "טעם", "לחם", "ושאינו", "אוכל", "מלחמן", "של", "ישראל", "אינו", "טועם", "טעם", "לחם", "ה'", "לא", "קראו", "רב", "אמר", "אלו", "הדיינין", "ושמואל", "אמר", "אלו", "מלמדי", "תינוקות"]

def words : List String := paragraph11 ++ paragraph12
abbrev alphabetical (first second : Nat) : Bool := first < second
abbrev meant (ravView isJudge isTeacher : Bool) : Bool := if ravView then isJudge else isTeacher

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 6 = ["אמר", "רבא", "אמר", "רבי", "יוחנן", "בשביל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 3 = ["רבי", "יוחנן", "בשביל"]) else
  if p = «rav» then decide ((words.drop 59).take 4 = ["רב", "אמר", "אלו", "הדיינין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 63).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 4 = ["בשביל", "מרגלים", "שאמרו", "בפיהם"]) ∧
    (alphabetical 17 16 = false ∧ alphabetical 16 17 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 59).take 4 = ["רב", "אמר", "אלו", "הדיינין"]) ∧
    (meant true j t = j ∧ meant false j t = t ∧ (meant true j t = meant false j t ↔ j = t)) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases t <;> decide

end Talmud.SpiesSpokeBeforeTheySaw
