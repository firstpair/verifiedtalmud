import VerifiedTalmud.Catalog
/-! 91a:6–9. The first flag marks a slave and the second property he acquired. Canaan was cursed to be a slave, and what a slave acquires belongs to his master. They asked for three days, found no answer and fled; the definition gives the days remaining. -/
namespace Talmud.GevihaBenPesisaBeforeAlexander
open Catalog

def paragraph6 : List String := ["ת\"ר", "בעשרים", "וארבעה", "בניסן", "איתנטילו", "דימוסנאי", "מיהודה", "ומירושלים", "כשבאו", "בני", "אפריקיא", "לדון", "עם", "ישראל", "לפני", "אלכסנדרוס", "מוקדון", "אמרו", "לו", "ארץ", "כנען", "שלנו", "היא", "דכתיב", "(במדבר", "לד,", "ב)", "ארץ", "כנען", "לגבולותיה", "וכנען", "אבוהון", "דהנהו", "אינשי", "הוה"]
def paragraph7 : List String := ["אמר", "להו", "גביהא", "בן", "פסיסא", "לחכמים", "תנו", "לי", "רשות", "ואלך", "ואדון", "עמהן", "לפני", "אלכסנדרוס", "מוקדון", "אם", "ינצחוני", "אמרו", "הדיוט", "שבנו", "נצחתם", "ואם", "אני", "אנצח", "אותם", "אמרו", "להם", "תורת", "משה", "נצחתכם", "נתנו", "לו", "רשות", "והלך", "ודן", "עמהם"]
def paragraph8 : List String := ["אמר", "להם", "מהיכן", "אתם", "מביאים", "ראייה", "אמרו", "לו", "מן", "התורה", "אמר", "להן", "אף", "אני", "לא", "אביא", "לכם", "ראייה", "אלא", "מן", "התורה", "שנאמר", "(בראשית", "ט,", "כה)", "ויאמר", "ארור", "כנען", "עבד", "עבדים", "יהיה", "לאחיו", "עבד", "שקנה", "נכסים", "עבד", "למי", "ונכסים", "למי", "ולא", "עוד", "אלא", "שהרי", "כמה", "שנים", "שלא", "עבדתונו"]
def paragraph9 : List String := ["אמר", "להם", "אלכסנדרוס", "מלכא", "החזירו", "לו", "תשובה", "אמרו", "לו", "תנו", "לנו", "זמן", "שלשה", "ימים", "נתן", "להם", "זמן", "בדקו", "ולא", "מצאו", "תשובה", "מיד", "ברחו", "והניחו", "שדותיהן", "כשהן", "זרועות", "וכרמיהן", "כשהן", "נטועות", "ואותה", "שנה", "שביעית", "היתה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev slaveKeeps (isSlave acquired : Bool) := acquired && !isSlave
abbrev daysLeft (granted used : Nat) : Nat := granted - used

def inPassage (p : Person) : Bool :=
  if p = «gevia-ben-pesisa» then decide ((words.drop 37).take 3 = ["גביהא", "בן", "פסיסא"]) else
  if p = «alexander» then decide ((words.drop 14).take 3 = ["לפני", "אלכסנדרוס", "מוקדון"]) else
  if p = «canaan» then decide ((words.drop 96).take 3 = ["ויאמר", "ארור", "כנען"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «gevia-ben-pesisa» = true ∧
     inPassage «alexander» = true ∧
     inPassage «canaan» = true ∧
     (words.drop 96).take 3 = ["ויאמר", "ארור", "כנען"]) ∧
    (slaveKeeps true a = false ∧ slaveKeeps false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (u : Nat) :
    (inPassage «gevia-ben-pesisa» = true ∧
     inPassage «alexander» = true ∧
     inPassage «canaan» = true ∧
     (words.drop 127).take 5 = ["תנו", "לנו", "זמן", "שלשה", "ימים"]) ∧
    (daysLeft 3 3 = 0 ∧ daysLeft 3 u + u ≥ 3) := by
  refine ⟨by decide, ?_⟩
  unfold daysLeft
  omega

end Talmud.GevihaBenPesisaBeforeAlexander
