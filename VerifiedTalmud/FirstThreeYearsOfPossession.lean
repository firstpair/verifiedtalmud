import VerifiedTalmud.Catalog
/-! 28a:1–2, 28a:6–7. For seasonal land take Rabbi Yishmael’s two three-month segments and the full middle year. Eighteen months suffice on that reading but fail the continuous-use measure. Rabbi Yoḥanan reports a status acquired after three completed events. The fourth goring incurs full damages because the status already exists. -/
namespace Talmud.FirstThreeYearsOfPossession
open Catalog

def paragraph1 : List String := ["מתני׳", "חזקת", "הבתים", "והבורות", "והשיחין", "והמערות", "והשובכות", "והמרחצאות", "ובית", "הבדין", "ובית", "השלחין", "והעבדים", "וכל", "שהוא", "עושה", "פירות", "תדיר", "חזקתן", "שלש", "שנים", "מיום", "ליום"]
def paragraph2 : List String := ["שדה", "הבעל", "חזקתה", "שלש", "שנים", "ואינן", "מיום", "ליום"]
def paragraph6 : List String := ["גמ׳", "אמר", "ר'", "יוחנן", "שמעתי", "מהולכי", "אושא", "שהיו", "אומרים", "מנין", "לחזקה", "ג'", "שנים", "משור", "המועד", "מה", "שור", "המועד", "כיון", "שנגח", "ג'", "נגיחות", "נפק", "לי'", "מחזקת", "תם", "וקם", "ליה", "בחזקת", "מועד", "ה\"נ", "כיון", "דאכלה", "תלת", "שנין", "נפק", "לה", "מרשות", "מוכר", "וקיימא", "לה", "ברשות", "לוקח"]
def paragraph7 : List String := ["אי", "מה", "שור", "המועד", "עד", "נגיחה", "רביעית", "לא", "מיחייב", "ה\"נ", "עד", "שנה", "רביעית", "לא", "קיימא", "ברשותיה", "הכי", "השתא", "התם", "מכי", "נגח", "שלש", "נגיחות", "הוי", "מועד"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph7
def context28ap6 : List String := ["גמ׳", "אמר", "ר'", "יוחנן", "שמעתי", "מהולכי", "אושא", "שהיו", "אומרים", "מנין", "לחזקה", "ג'", "שנים", "משור", "המועד", "מה", "שור", "המועד", "כיון", "שנגח", "ג'", "נגיחות", "נפק", "לי'", "מחזקת", "תם", "וקם", "ליה", "בחזקת", "מועד", "ה\"נ", "כיון", "דאכלה", "תלת", "שנין", "נפק", "לה", "מרשות", "מוכר", "וקיימא", "לה", "ברשות", "לוקח"]
def context28ap3 : List String := ["ר'", "ישמעאל", "אומר", "ג'", "חדשים", "בראשונה", "ג'", "באחרונה", "ושנים", "עשר", "חדש", "באמצע", "הרי", "י\"ח", "חדש"]
def continuous (months : Nat) := decide (36 ≤ months)
def seasonal (first last : Nat) := decide (3 ≤ first ∧ 3 ≤ last)
def established (completed : Nat) := decide (3 ≤ completed)
def fullDamages (goring : Nat) := established (goring-1)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context28ap6.drop 1).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context28ap3.drop 0).take 3 = ["ר'", "ישמעאל", "אומר"]) else
  false

theorem seasonalField  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 5 = ["חזקתן", "שלש", "שנים", "מיום", "ליום"] ∧
     (words.drop 28).take 3 = ["ואינן", "מיום", "ליום"]) ∧
    (seasonal 3 3 = true ∧ continuous (3+12+3) = false ∧ continuous 36 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem thirdAndFourth  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 3 = ["שמעתי", "מהולכי", "אושא"] ∧
     (words.drop 93).take 6 = ["מכי", "נגח", "שלש", "נגיחות", "הוי", "מועד"]) ∧
    (established 3 = true ∧ fullDamages 3 = false ∧ fullDamages 4 = established 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstThreeYearsOfPossession
