import VerifiedTalmud.Catalog
/-! 21a:5–7. Track Rabbi Yohanan’s explanation of the unfulfilled duty while varying the seating location. Limit the exception to teaching needed by the public. Other duties are outside its scope. -/
namespace Talmud.TheBedAndThePublicNeedForTeaching
open Catalog

def paragraph5 : List String := ["והתניא", "ישב", "על", "גבי", "מטה", "על", "גבי", "כסא", "על", "גבי", "אודייני", "(גדולה", "ע\"ג", "קרקע", "מכולן)", "לא", "יצא", "ידי", "חובתו", "וא\"ר", "יוחנן", "שלא", "קיים", "כפיית", "המטה"]
def paragraph6 : List String := ["א\"ל", "כעין", "ארצה"]
def paragraph7 : List String := ["ת\"ר", "(ואלו)", "דברים", "שאבל", "אסור", "בהן", "אסור", "במלאכה", "וברחיצה", "ובסיכה", "ובתשמיש", "המטה", "ובנעילת", "הסנדל", "ואסור", "לקרות", "בתורה", "ובנביאים", "ובכתובים", "ולשנות", "במשנה", "במדרש", "ובהלכות", "ובהש\"ס", "ובאגדות", "ואם", "היו", "רבים", "צריכין", "לו", "אינו", "נמנע", "ומעשה", "ומת", "בנו", "של", "ר'", "יוסי", "בציפורי", "ונכנס", "לבית", "המדרש", "ודרש", "כל", "היום", "כולו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev bedDuty (_onGround overturned : Bool) := overturned
abbrev exception (teaching needed : Bool) := teaching && needed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 65).take 1 = ["יוסי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 10 = ["לא", "יצא", "ידי", "חובתו", "וא\"ר", "יוחנן", "שלא", "קיים", "כפיית", "המטה"] ∧
     (words.drop 26).take 2 = ["כעין", "ארצה"]) ∧
    (bedDuty true b = bedDuty false b ∧ (bedDuty true b = true ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 53).take 7 = ["ואם", "היו", "רבים", "צריכין", "לו", "אינו", "נמנע"] ∧
     (words.drop 67).take 7 = ["ונכנס", "לבית", "המדרש", "ודרש", "כל", "היום", "כולו"]) ∧
    (exception t true ≠ exception t false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheBedAndThePublicNeedForTeaching
