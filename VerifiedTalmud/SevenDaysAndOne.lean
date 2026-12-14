import VerifiedTalmud.Catalog
/-! 4a:3–5. Add the seven days of separation to the day of service. Two scholars instruct him on each of the seven days. -/
namespace Talmud.SevenDaysAndOne
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "ולטעמיך", "מי", "ניחא", "במלואים", "דם", "הכא", "מים", "הא", "לא", "קשיא", "דתני", "רבי", "חייא", "נכנסו", "מים", "תחת", "דם", "אלא", "לדידך", "הזאה", "בסיני", "מי", "הואי", "אמר", "ליה", "מעלה", "בעלמא"]
def paragraph4 : List String := ["תניא", "כוותי'", "דרבי", "יוחנן", "תניא", "כוותיה", "דריש", "לקיש", "תניא", "כוותיה", "דר'", "יוחנן", "(ויקרא", "טז,", "ג)", "בזאת", "יבא", "אהרן", "אל", "הקדש", "במה", "שאמור", "בענין", "מאי", "היא", "בענין", "דמלואים", "ומה", "אמור", "בענין", "דמלואים", "אהרן", "פירש", "שבעה", "ושמש", "יום", "אחד", "ומשה", "מסר", "לו", "כל", "שבעה", "כדי", "לחנכו", "בעבודה"]
def paragraph5 : List String := ["ואף", "לדורות", "כהן", "גדול", "פורש", "שבעה", "ומשמש", "יום", "אחד", "ושני", "תלמידי", "חכמים", "מתלמידיו", "של", "משה", "לאפוקי", "צדוקין", "מוסרין", "לו", "כל", "שבעה", "כדי", "לחנכו", "בעבודה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5


def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 13).take 2 = ["רבי", "חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 35).take 2 = ["דריש", "לקיש"]) else
  if p = «aaron» then decide ((words.drop 46).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((words.drop 66).take 1 = ["ומשה"]) else
  false

theorem textualCase (s d : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 60).take 6 = ["אהרן", "פירש", "שבעה", "ושמש", "יום", "אחד"]) ∧
    (s = 7 → d = 1 → s + d = 8) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 83).take 6 = ["ושני", "תלמידי", "חכמים", "מתלמידיו", "של", "משה"]) ∧
    (d = 7 → 2 * d = 14) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenDaysAndOne
