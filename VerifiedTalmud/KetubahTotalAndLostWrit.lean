import VerifiedTalmud.Catalog
/-! 18a:1, 18a:10. Take the basic one hundred or two hundred as fixed. On the reading proposed here, an additional positive written undertaking gives the phrase a contrast absent for the principal alone. Compare immediate recovery with delay. In this reading a busy route and established namesakes in the same town together create the stated concern. -/
namespace Talmud.KetubahTotalAndLostWrit
open Catalog

def paragraph1 : List String := ["מאי", "גובה", "את", "הכל", "מנה", "ומאתים", "הוא", "דאית", "לה"]
def paragraph10 : List String := ["ורמינהו", "(גיטין", "כז", "א)", "המביא", "גט", "ואבד", "הימנו", "מצאו", "לאלתר", "כשר", "אם", "לאו", "פסול"]

def words : List String := paragraph1 ++ paragraph10
def context17bp10 : List String := ["דיקא", "נמי", "דקתני", "גובה", "את", "הכל", "אי", "אמרת", "בשלמא", "דכתב", "לה", "היינו", "דקא", "תני", "גובה", "את", "הכל", "אלא", "אי", "אמרת", "דלא", "כתב", "לה"]
def context18ap11 : List String := ["אמר", "רבה", "לא", "קשיא", "כאן", "במקום", "שהשיירות", "מצויות", "כאן", "במקום", "שאין", "השיירות", "מצויות"]
def context18ap12 : List String := ["ואפי'", "במקום", "שהשיירות", "מצויות", "והוא", "שהוחזקו", "שני", "יוסף", "בן", "שמעון", "בעיר", "אחת"]
def total (base extra : Nat) (written : Bool) := base + if written then extra else 0
def risk (late busy namesakes : Bool) := late && busy && namesakes
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context18ap11.drop 0).take 4 = ["אמר", "רבה", "לא", "קשיא"]) else
  false

theorem wording (amount addition : Nat) :
    ((words.drop 0).take 9 = ["מאי", "גובה", "את", "הכל", "מנה", "ומאתים", "הוא", "דאית", "לה"]) ∧
    (((context17bp10.drop 18).take 5 = ["אי", "אמרת", "דלא", "כתב", "לה"]) ∧ (0 < addition → total amount addition false = amount ∧ amount < total amount addition true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [total]

theorem lostAndFound (busy same : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 13).take 10 = ["המביא", "גט", "ואבד", "הימנו", "מצאו", "לאלתר", "כשר", "אם", "לאו", "פסול"]) ∧
    (((context18ap12.drop 6).take 6 = ["שני", "יוסף", "בן", "שמעון", "בעיר", "אחת"]) ∧ (risk false busy same = false ∧ risk true busy same = (busy && same))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases busy <;> cases same <;> decide

end Talmud.KetubahTotalAndLostWrit
