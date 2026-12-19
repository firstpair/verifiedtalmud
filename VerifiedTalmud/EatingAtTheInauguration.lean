import VerifiedTalmud.Catalog
/-! 56a:12. Compare the wording attributed to Rabbi Yosei son of Rabbi Yehuda with Ravina’s deletion of eating. A special one-time command makes both predict eating there. Use slaughter for the specified lesser offerings and eating for the most sacred offerings. Only ordinary eating separates the accounts. -/
namespace Talmud.EatingAtTheInauguration
open Catalog

def words : List String := ["והכתיב", "(ויקרא", "ח,", "לא)", "בשלו", "את", "הבשר", "פתח", "אהל", "מועד", "ושם", "תאכלו", "אותו", "קדשי", "שעה", "שאני:"]

def context56ap11 : List String := ["ולאכילה", "לא", "בעינן", "כנגד", "הפתח", "והתניא", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "שני", "פשפשין", "היו", "בבית", "החליפות", "גובהן", "שמונה", "כדי", "להכשיר", "את", "העזרה", "לאכילת", "קדשי", "קדשים", "ולשחיטת", "קדשים", "קלים", "אמר", "רבינא", "סמי", "מכאן", "אכילה"]
def entrance (keepEating inauguration slaughter : Bool) := slaughter || inauguration || keepEating
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((context56ap11.drop 6).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  if p = «ravina-(i)» then decide ((context56ap11.drop 28).take 5 = ["אמר", "רבינא", "סמי", "מכאן", "אכילה"]) else
  false

theorem textualCase (once : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 4).take 9 = ["בשלו", "את", "הבשר", "פתח", "אהל", "מועד", "ושם", "תאכלו", "אותו"]) ∧
    (((context56ap11.drop 22).take 6 = ["לאכילת", "קדשי", "קדשים", "ולשחיטת", "קדשים", "קלים"]) ∧ (entrance true once false = entrance false once false ↔ once = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases once <;> decide

theorem consequence (once slaughter : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 3 = ["קדשי", "שעה", "שאני:"]) ∧
    (((context56ap11.drop 22).take 6 = ["לאכילת", "קדשי", "קדשים", "ולשחיטת", "קדשים", "קלים"]) ∧ (entrance true once slaughter ≠ entrance false once slaughter ↔ once = false ∧ slaughter = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases once <;> cases slaughter <;> decide

end Talmud.EatingAtTheInauguration
