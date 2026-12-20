import VerifiedTalmud.Catalog
/-! 41a:2–3, 41a:4–5, 41a:6. Sale and gift may come from the opponent or the opponent’s father. An heir need not explain the predecessor’s purchase. Mere absence of protest supplies no account of title. The Gemara considers pleading for the silent holder. Distinguish the conjectured story from the actual plea, which remains silence. The mnemonic introduces the sequence. Rav Naḥman treats the help given to Rav Anan as mistaken. Model the knowledge needed for that help to count as evidence of waiver. -/
namespace Talmud.SilenceAsAClaimOfTitle
open Catalog

def paragraph2 : List String := ["מתני׳", "כל", "חזקה", "שאין", "עמה", "טענה", "אינה", "חזקה", "כיצד", "אמר", "לו", "מה", "אתה", "עושה", "בתוך", "שלי", "והוא", "אמר", "לו", "שלא", "אמר", "לי", "אדם", "דבר", "מעולם", "אינה", "חזקה"]
def paragraph3 : List String := ["שמכרת", "לי", "שנתת", "לי", "במתנה", "אביך", "מכרה", "לי", "אביך", "נתנה", "לי", "במתנה", "הרי", "זו", "חזקה", "והבא", "משום", "ירושה", "אינו", "צריך", "טענה:"]
def paragraph4 : List String := ["גמ׳", "פשיטא"]
def paragraph5 : List String := ["מהו", "דתימא", "האי", "גברא", "מיזבן", "זבנה", "ליה", "האי", "ארעא", "ושטרא", "הוה", "ליה", "ואירכס", "והאי", "דקאמר", "הכי", "סבר", "אי", "אמינא", "מיזבן", "זבנה", "לי", "האי", "ארעא", "אמרי", "לי", "אחוי", "שטרך", "הלכך", "לימא", "ליה", "אנן", "דלמא", "שטרא", "הוה", "לך", "ואירכס", "כגון", "זה", "(משלי", "לא,", "ח)", "פתח", "פיך", "לאלם", "הוא", "קמ\"ל"]
def paragraph6 : List String := ["(ענ\"ב", "סימן)"]
def context41ap7 : List String := ["רב", "ענן", "שקל", "בידקא", "בארעיה", "אזל", "הדר", "גודא", "בארעיה", "דחבריה", "אתא", "לקמיה", "דרב", "נחמן", "א\"ל", "זיל", "הדר"]
def context41ap9 : List String := ["אמר", "ליה", "והא", "אחיל", "דאתא", "וסייע", "בגודא", "בהדאי", "אמר", "ליה", "מחילה", "בטעות", "היא", "את", "גופך", "אי", "הוה", "ידעת", "לא", "עבדת", "כי", "היכי", "דאת", "לא", "הוה", "ידעת", "הוא", "נמי", "לא", "הוה", "ידע"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6

inductive Basis where
  | silence | sale | gift | inheritance
  deriving DecidableEq
def supported : Basis → Bool
  | .silence => false
  | _ => true
def assistance (knowsLine helped : Bool) := knowsLine && helped

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((context41ap7.drop 0).take 2 = ["רב", "ענן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context41ap7.drop 12).take 2 = ["דרב", "נחמן"]) else
  false

theorem expressBasis (b : Basis) :
    ((words.drop 19).take 8 = ["שלא", "אמר", "לי", "אדם", "דבר", "מעולם", "אינה", "חזקה"] ∧
     (words.drop 42).take 6 = ["והבא", "משום", "ירושה", "אינו", "צריך", "טענה:"]) ∧
    ((supported b = false ↔ b = .silence)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem lostDeed (imagined : Bool) :
    ((words.drop 49).take 1 = ["פשיטא"] ∧
     (words.drop 82).take 5 = ["דלמא", "שטרא", "הוה", "לך", "ואירכס"]) ∧
    ((supported (if imagined then .sale else .silence) ≠ supported .silence ↔ imagined = true)) := by
  refine ⟨by decide, ?_⟩
  cases imagined <;> decide

theorem firstIncident (helped : Bool) :
    (inPassage «rav-anan» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context41ap9.drop 10).take 3 = ["מחילה", "בטעות", "היא"] ∧
     (words.drop 97).take 2 = ["(ענ\"ב", "סימן)"]) ∧
    (assistance false helped = false ∧ (assistance true helped = true ↔ helped = true)) := by
  refine ⟨by decide, ?_⟩
  cases helped <;> decide

end Talmud.SilenceAsAClaimOfTitle
