import VerifiedTalmud.Catalog
/-! 32b:2–3. Where he was forewarned he is flogged and does not pay. The first flag marks forewarning; the second an act carrying both money and lashes. “According to his wickedness”: one penalty for one wickedness. The flags mark lashes and payment. -/
namespace Talmud.LashesInsteadOfMoneyForewarned
open Catalog

def paragraph2 : List String := ["רבי", "יוחנן", "אמר", "אפי'", "תימא", "אחותו", "נערה", "כאן", "שהתרו", "בו", "כאן", "שלא", "התרו", "בו"]
def paragraph3 : List String := ["אלמא", "קסבר", "רבי", "יוחנן", "כל", "היכא", "דאיכא", "ממון", "ומלקות", "ואתרו", "ביה", "מילקא", "לקי", "ממונא", "לא", "משלם", "מנא", "ליה", "לר'", "יוחנן", "הא", "אמר", "קרא", "(דברים", "כה,", "ב)", "כדי", "רשעתו", "משום", "רשעה", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "שתי", "רשעיות", "וסמיך", "ליה", "ארבעים", "יכנו"]

def words : List String := paragraph2 ++ paragraph3
abbrev paysMoney (forewarned bothPenalties : Bool) := !bothPenalties || !forewarned
abbrev permittedPenalties (lashed pays : Bool) := !(lashed && pays)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["רבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["כאן", "שהתרו", "בו", "כאן", "שלא", "התרו", "בו"]) ∧
    (paysMoney true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 11 = ["משום", "רשעה", "אחת", "אתה", "מחייבו", "ואי", "אתה", "מחייבו", "משום", "שתי", "רשעיות"]) ∧
    (permittedPenalties true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LashesInsteadOfMoneyForewarned
