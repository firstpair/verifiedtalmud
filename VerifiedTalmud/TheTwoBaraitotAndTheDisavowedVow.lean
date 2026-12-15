import VerifiedTalmud.Catalog
/-! 81b:13–14. Compare the authority of the initial undertaking with a test based only on willingness to vow with the required accompaniments. The reply allows Rabbi Yohanan to retain the willingness explanation for the earlier report and accept Hizkiyya’s first-statement reading for the latter. -/
namespace Talmud.TheTwoBaraitotAndTheDisavowedVow
open Catalog

def paragraph13 : List String := ["תא", "שמע", "האומר", "הרי", "עלי", "תודה", "בלא", "לחם", "וזבח", "בלא", "נסכים", "ואמרו", "לו", "הבא", "תודה", "ולחמה", "וזבח", "ונסכים", "ואומר", "אילו", "הייתי", "יודע", "שכן", "לא", "הייתי", "נודר", "כופין", "אותו", "ואומר", "לו", "(דברים", "יב,", "כח)", "שמור", "ושמעת"]
def paragraph14 : List String := ["בשלמא", "לחזקיה", "ניחא", "ליה", "אלא", "לר'", "יוחנן", "קשיא", "אמר", "לך", "ר'", "יוחנן", "הא", "ודאי", "בית", "שמאי", "היא"]

def words : List String := paragraph13 ++ paragraph14
abbrev binding (firstControls wouldVow : Bool) := firstControls || wouldVow

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 36).take 1 = ["לחזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 9 = ["אילו", "הייתי", "יודע", "שכן", "לא", "הייתי", "נודר", "כופין", "אותו"]) ∧
    (binding f false = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 4 = ["בשלמא", "לחזקיה", "ניחא", "ליה"] ∧
     (words.drop 43).take 9 = ["אמר", "לך", "ר'", "יוחנן", "הא", "ודאי", "בית", "שמאי", "היא"]) ∧
    (binding false true = true ∧ binding true false = true ∧ binding false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoBaraitotAndTheDisavowedVow
