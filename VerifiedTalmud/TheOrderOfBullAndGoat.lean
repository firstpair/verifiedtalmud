import VerifiedTalmud.Catalog
/-! 40a:6–10. Take the inner bull service as valid independently of the goat. The goat service under examination is valid only when preceded by the bull. The ordered pair records bull and goat in that order. The statute excludes the proposed reversal involving the inner service. The next reply on Rabbi Yehuda supplies an outer-service alternative. Test the logical distinction behind the challenge by allowing a change in order while requiring the act itself. -/
namespace Talmud.TheOrderOfBullAndGoat
open Catalog

def paragraph6 : List String := ["ת\"ש", "פר", "מעכב", "את", "השעיר"]
def paragraph7 : List String := ["ושעיר", "אין", "מעכב", "את", "הפר", "במתנות", "שבפנים"]
def paragraph8 : List String := ["בשלמא", "פר", "מעכב", "את", "השעיר", "דאי", "אקדמיה", "לשעיר", "מקמי", "פר", "לא", "עבד", "ולא", "כלום", "אלא", "שעיר", "אין", "מעכב", "את", "הפר", "מאי", "ניהו"]
def paragraph9 : List String := ["אילימא", "דאי", "אקדים", "מתנות", "דפר", "בהיכל", "מקמי", "מתנות", "דשעיר", "בפנים", "חוקה", "כתיב", "בהו"]
def paragraph10 : List String := ["אלא", "לאו", "דאקדים", "מתנות", "דפר", "בפנים", "מקמי", "הגרלה", "ומדסדרא", "לא", "מעכבא", "עיקרא", "הגרלה", "נמי", "לא", "מעכבא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def context40ap11 : List String := ["לא", "דאקדים", "מתנות", "דפר", "במזבח", "מקמי", "מתנות", "דשעיר", "בהיכל", "ורבי", "יהודה", "היא", "דאמר", "דברים", "הנעשין", "בבגדי", "לבן", "בחוץ", "לא", "מעכבי"]
def inner (bullFirst : Bool) := (true, bullFirst)
def consistent (sequenceWaived essential : Bool) (performed : Bool) :=
  sequenceWaived && (!essential || performed)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context40ap11.drop 9).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (b : Bool) :
    ((words.drop 1).take 4 = ["פר", "מעכב", "את", "השעיר"] ∧
     (words.drop 5).take 5 = ["ושעיר", "אין", "מעכב", "את", "הפר"] ∧
     (words.drop 17).take 9 = ["דאי", "אקדמיה", "לשעיר", "מקמי", "פר", "לא", "עבד", "ולא", "כלום"]) ∧
    ((inner b).1 ≠ (inner b).2 ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 3 = ["חוקה", "כתיב", "בהו"] ∧
     (words.drop 53).take 2 = ["מקמי", "הגרלה"] ∧
     (words.drop 58).take 5 = ["עיקרא", "הגרלה", "נמי", "לא", "מעכבא"]) ∧
    (((context40ap11.drop 1).take 8 = ["דאקדים", "מתנות", "דפר", "במזבח", "מקמי", "מתנות", "דשעיר", "בהיכל"]) ∧ (consistent true e true = true ∧ (consistent true e false = true ↔ e = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheOrderOfBullAndGoat
