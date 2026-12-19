import VerifiedTalmud.Catalog
/-! 19b:14–16. Distinguish the relation “facing” from identification of the nape. In the two-sided model Jeremiah’s contrast with the face fixes the nape at the back. Two reports of Rabbi Ḥiyya’s sons differ on whether moving the passages is essential. Use the premise on 20a:1 that moving them would also permit cutting. Only optional movement explains valid pinching with invalid cutting. -/
namespace Talmud.OppositeTheFaceAndTheNape
open Catalog

def paragraph14 : List String := ["מנהני", "מילי", "דתנו", "רבנן", "ממול", "ערפו", "מול", "הרואה", "את", "העורף", "וכן", "הוא", "אומר", "(במדבר", "כב,", "ה)", "והוא", "יושב", "ממולי", "ואומר", "(ירמיהו", "ב,", "כז)", "כי", "פנו", "אלי", "עורף", "ולא", "פנים", "מאי", "ואומר", "וכי", "תימא", "עורף", "גופיה", "לא", "ידעינן", "היכא", "דנדע", "מול", "דידיה", "היכא", "תא", "שמע", "כי", "פנו", "אלי", "עורף", "ולא", "פנים", "מכלל", "דעורף", "להדי", "פנים"]
def paragraph15 : List String := ["אמרי", "בני", "ר'", "חייא", "מצות", "מליקה", "מחזיר", "סימנים", "לאחורי", "העורף", "ומולק", "איכא", "דאמרי", "אף", "מחזיר", "ואיכא", "דאמרי", "מחזיר", "דוקא"]
def paragraph16 : List String := ["ומסתברא", "כמאן", "דאמר", "אף", "מחזיר", "ממאי", "מדקתני", "השוחט", "מן", "העורף", "שחיטתו", "פסולה", "המולק", "מן", "העורף", "מליקתו", "כשרה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
def context19bp14 : List String := ["מנהני", "מילי", "דתנו", "רבנן", "ממול", "ערפו", "מול", "הרואה", "את", "העורף", "וכן", "הוא", "אומר", "(במדבר", "כב,", "ה)", "והוא", "יושב", "ממולי", "ואומר", "(ירמיהו", "ב,", "כז)", "כי", "פנו", "אלי", "עורף", "ולא", "פנים", "מאי", "ואומר", "וכי", "תימא", "עורף", "גופיה", "לא", "ידעינן", "היכא", "דנדע", "מול", "דידיה", "היכא", "תא", "שמע", "כי", "פנו", "אלי", "עורף", "ולא", "פנים", "מכלל", "דעורף", "להדי", "פנים"]
def context20ap1 : List String := ["ואי", "ס\"ד", "מחזיר", "דוקא", "מאי", "איריא", "מולק", "אפי'", "שוחט", "נמי", "אלא", "לאו", "שמע", "מינה", "אף", "מחזיר", "ומתני'", "בדלא", "אהדר"]
inductive Side where
  | front | back
  deriving DecidableEq
def opposite : Side → Side
  | .front => .back
  | .back => .front
def pinch (requireMove moved : Bool) := !requireMove || moved
def cut (moved : Bool) := moved
def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((context19bp14.drop 20).take 3 = ["(ירמיהו", "ב,", "כז)"]) else
  false

theorem textualCase (s : Side) :
    (inPassage «jeremiah» = true ∧
     (words.drop 4).take 6 = ["ממול", "ערפו", "מול", "הרואה", "את", "העורף"] ∧
     (words.drop 16).take 3 = ["והוא", "יושב", "ממולי"] ∧
     (words.drop 23).take 6 = ["כי", "פנו", "אלי", "עורף", "ולא", "פנים"] ∧
     (words.drop 50).take 4 = ["מכלל", "דעורף", "להדי", "פנים"]) ∧
    ((opposite s = .front ↔ s = .back) ∧ opposite (opposite s) = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (strict moved : Bool) :
    ((words.drop 55).take 3 = ["בני", "ר'", "חייא"] ∧
     (words.drop 65).take 8 = ["איכא", "דאמרי", "אף", "מחזיר", "ואיכא", "דאמרי", "מחזיר", "דוקא"] ∧
     (words.drop 80).take 10 = ["השוחט", "מן", "העורף", "שחיטתו", "פסולה", "המולק", "מן", "העורף", "מליקתו", "כשרה"]) ∧
    (((context20ap1.drop 10).take 9 = ["אלא", "לאו", "שמע", "מינה", "אף", "מחזיר", "ומתני'", "בדלא", "אהדר"]) ∧ ((pinch strict moved = true ∧ cut moved = false) ↔ strict = false ∧ moved = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases strict <;> cases moved <;> decide

end Talmud.OppositeTheFaceAndTheNape
