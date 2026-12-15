import VerifiedTalmud.Catalog
/-! 68b:4–8. The request concerns building the Temple. Distinguish the king, his interlocutor and the minister named as custodian. Follow the sequence from the minister to the bird to the servant in the aligned account. Possession at the end does not itself establish a loan. -/
namespace Talmud.SolomonAndCustodyOfTheShamir
open Catalog

def paragraph4 : List String := ["למחר", "אמר", "להו", "ואמאי", "לא", "קא", "בעי", "לי", "מלכא", "לגביה", "אמרו", "ליה", "אנסיה", "מיכלא", "שקל", "לבינתא", "מחברתה", "אותבה", "אארעא", "אתו", "אמרו", "ליה", "לשלמה", "אמר", "להו", "הכי", "אמר", "לכו", "נגידו", "מיניה", "מיכליה"]
def paragraph5 : List String := ["[לסוף]", "תלתא", "יומי", "עייל", "לקמיה", "שקל", "קניא", "ומשח", "ארבעה", "גרמידי", "ושדא", "קמיה", "א\"ל", "מכדי", "כי", "מיית", "ההוא", "גברא", "לית", "ליה", "בהדין", "עלמא", "אלא", "ד'", "גרמידי", "השתא", "כבשתיה", "לכולי", "עלמא", "ולא", "שבעת", "עד", "דכבשת", "נמי", "לדידי"]
def paragraph6 : List String := ["א\"ל", "לא", "קא", "בעינא", "מינך", "מידי", "בעינא", "דאיבנייה", "לבית", "המקדש", "וקא", "מיבעי", "לי", "שמירא", "א\"ל", "לדידי", "לא", "מסיר", "לי", "לשרא", "דימא", "מסיר", "ליה", "ולא", "יהיב", "ליה", "אלא", "לתרנגולא", "ברא", "דמהימן", "ליה", "אשבועתיה"]
def paragraph7 : List String := ["ומאי", "עבד", "ביה", "ממטי", "ליה", "לטורי", "דלית", "בהו", "ישוב", "ומנח", "לה", "אשינא", "דטורא", "ופקע", "טורא", "ומנקיט", "מייתי", "ביזרני", "מאילני", "ושדי", "התם", "והוי", "ישוב", "והיינו", "דמתרגמינן", "נגר", "טורא"]
def paragraph8 : List String := ["בדקו", "קינא", "דתרנגולא", "ברא", "דאית", "ליה", "בני", "וחפויה", "לקיניה", "זוגיתא", "חיורתי", "כי", "אתא", "בעי", "למיעל", "ולא", "מצי", "אזל", "אייתי", "שמירא", "ואותביה", "עלויה", "רמא", "ביה", "קלא", "שדייה", "שקליה", "אזל", "חנק", "נפשיה", "אשבועתיה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
inductive Holder where | king | ashmedai | seaMinister | bird | servant deriving DecidableEq
abbrev entrusted (h : Holder) := h == .seaMinister
abbrev loan (h : Holder) := h == .bird
abbrev sequence := [Holder.seaMinister,.bird,.servant]

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 22).take 1 = ["לשלמה"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     (words.drop 20).take 3 = ["אמרו", "ליה", "לשלמה"] ∧
     (words.drop 72).take 8 = ["בעינא", "דאיבנייה", "לבית", "המקדש", "וקא", "מיבעי", "לי", "שמירא"] ∧
     (words.drop 81).take 8 = ["לדידי", "לא", "מסיר", "לי", "לשרא", "דימא", "מסיר", "ליה"]) ∧
    (entrusted .king = false ∧ entrusted .ashmedai = false ∧ entrusted .seaMinister = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     (words.drop 89).take 6 = ["ולא", "יהיב", "ליה", "אלא", "לתרנגולא", "ברא"] ∧
     (words.drop 101).take 3 = ["ממטי", "ליה", "לטורי"] ∧
     (words.drop 150).take 2 = ["שדייה", "שקליה"]) ∧
    (sequence.filter loan = [.bird] ∧ sequence.getLast? = some .servant ∧ loan .servant = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SolomonAndCustodyOfTheShamir
