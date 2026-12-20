import VerifiedTalmud.Catalog
/-! 6b:6. The scroll reported by Rav from Rabbi Ḥiyya’s house initially seems to assign one offering in all. Rabbi Yoḥanan counts one per distinct labor in the same lapse. The two agree on a nonempty set only for a singleton. Index the thirty-nine categories and reserve one unspecified exception for the capital sanction. Inclusion of carrying eliminates just that index from consideration as the exception. -/
namespace Talmud.OneOfTheThirtyNine
open Catalog

def words : List String := ["אמר", "מר", "אם", "הוציא", "והכניס", "בשוגג", "חייב", "חטאת", "במזיד", "ענוש", "כרת", "ונסקל", "בשוגג", "חייב", "חטאת", "פשיטא", "במזיד", "ענוש", "כרת", "ונסקל", "אצטריכא", "ליה"]
def context6bp7 : List String := ["הא", "נמי", "פשיטא", "הא", "קמ\"ל", "כדרב", "דא\"ר", "מצאתי", "מגלת", "סתרים", "בי", "רבי", "חייא", "וכתוב", "בה", "איסי", "בן", "יהודה", "אומר", "אבות", "מלאכות", "מ'", "חסר", "אחת", "ואינו", "חייב", "אלא", "אחת"]
def context6bp8 : List String := ["איני", "והתנן", "אבות", "מלאכות", "מ'", "חסר", "אחת", "והוינן", "בה", "מנינא", "למה", "לי", "ואמר", "רבי", "יוחנן", "שאם", "עשאן", "כולן", "בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת"]
def context6bp9 : List String := ["אלא", "אימא", "אינו", "חייב", "על", "אחת", "מהן", "והא", "קמ\"ל", "הא", "מהנך", "דלא", "מספקן:"]


def capitalCandidate (excepted labor : Fin 39) := labor != excepted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context6bp7.drop 5).take 1 = ["כדרב"]) else
  if p = «rabbi-chiyya» then decide ((context6bp7.drop 10).take 3 = ["בי", "רבי", "חייא"]) else
  if p = «issi-b-yehudah» then decide ((context6bp7.drop 15).take 4 = ["איסי", "בן", "יהודה", "אומר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context6bp8.drop 12).take 3 = ["ואמר", "רבי", "יוחנן"]) else
  false

theorem twoScopes (n : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «issi-b-yehudah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context6bp7.drop 24).take 4 = ["ואינו", "חייב", "אלא", "אחת"] ∧
     (context6bp8.drop 18).take 7 = ["בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 12).take 4 = ["בשוגג", "חייב", "חטאת", "פשיטא"]) ∧
    (0 < n → (n = 1 ↔ ¬ (2 ≤ n)) ∧ 40 - 1 ≠ 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem excludedException (e carrying : Fin 39) :
    (inPassage «issi-b-yehudah» = true ∧
     (context6bp9.drop 2).take 5 = ["אינו", "חייב", "על", "אחת", "מהן"] ∧
     (context6bp9.drop 9).take 4 = ["הא", "מהנך", "דלא", "מספקן:"] ∧
     (words.drop 16).take 6 = ["במזיד", "ענוש", "כרת", "ונסקל", "אצטריכא", "ליה"]) ∧
    (capitalCandidate e carrying = true ↔ e ≠ carrying) := by
  refine ⟨by decide, ?_⟩
  simp [capitalCandidate, ne_comm]

end Talmud.OneOfTheThirtyNine
