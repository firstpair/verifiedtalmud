import VerifiedTalmud.Catalog
/-! 21a:7, 21a:19. Compare the ordinary listed items of Rabbi Meir and the unmarked wares of Rabbi Shimon ben Elazar with Rabbi Yehuda’s examples containing an unusual object. Limit the contrast to these descriptions. The introductory word continues into Abaye and Rava’s dispute. Assume the ordinary unmarked item leads to despair upon discovery of its loss. Exclude flood cases. A mark or prior awareness eliminates the disagreement here. -/
namespace Talmud.FoundItemsAndUnnoticedLoss
open Catalog

def paragraph7 : List String := ["מתני׳", "אלו", "מציאות", "שלו", "ואלו", "חייב", "להכריז"]
def paragraph19 : List String := ["איתמר"]
def context21ap8 : List String := ["אלו", "מציאות", "שלו", "מצא", "פירות", "מפוזרין", "מעות", "מפוזרות", "כריכות", "ברשות", "הרבים", "ועגולי", "דבילה", "ככרות", "של", "נחתום", "מחרוזות", "של", "דגים", "וחתיכות", "של", "בשר", "וגיזי", "צמר", "הלקוחין", "ממדינתן", "ואניצי", "פשתן", "ולשונות", "של", "ארגמן", "הרי", "אלו", "שלו", "דברי", "רבי", "מאיר"]
def context21ap9 : List String := ["ר'", "יהודה", "אומר", "כל", "שיש", "בו", "שינוי", "חייב", "להכריז", "כיצד", "מצא", "עגול", "ובתוכו", "חרס", "ככר", "ובתוכו", "מעות"]
def context21ap10 : List String := ["רבי", "שמעון", "בן", "אלעזר", "אומר", "כל", "כלי", "אנפוריא", "אין", "חייב", "להכריז:"]
def context21bp1 : List String := ["יאוש", "שלא", "מדעת", "אביי", "אמר", "לא", "הוי", "יאוש", "ורבא", "אמר", "הוי", "יאוש"]
def context21bp2 : List String := ["בדבר", "שיש", "בו", "סימן", "כולי", "עלמא", "לא", "פליגי", "דלא", "הוי", "יאוש", "ואף", "על", "גב", "דשמעיניה", "דמיאש", "לסוף", "לא", "הוי", "יאוש", "דכי", "אתא", "לידיה", "באיסורא", "הוא", "דאתא", "לידיה", "דלכי", "ידע", "דנפל", "מיניה", "לא", "מיאש", "מימר", "אמר", "סימנא", "אית", "לי", "בגויה", "יהבנא", "סימנא", "ושקילנא", "ליה"]
def context21bp4 : List String := ["כי", "פליגי", "בדבר", "שאין", "בו", "סימן", "אביי", "אמר", "לא", "הוי", "יאוש", "דהא", "לא", "ידע", "דנפל", "מיניה", "רבא", "אמר", "הוי", "יאוש", "דלכי", "ידע", "דנפל", "מיניה", "מיאש", "מימר", "אמר", "סימנא", "לית", "לי", "בגויה", "מהשתא", "הוא", "דמיאש"]
def words : List String := paragraph7 ++ paragraph19

def announce (altered ordinaryList : Bool) := altered || !ordinaryList
def effective (rava aware marked : Bool) := !marked && (aware || rava)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context21ap8.drop 34).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context21ap9.drop 1).take 2 = ["יהודה", "אומר"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((context21ap10.drop 0).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  if p = «abaye» then decide ((context21bp1.drop 3).take 2 = ["אביי", "אמר"]) else
  if p = «rava» then decide ((context21bp1.drop 8).take 2 = ["ורבא", "אמר"]) else
  false

theorem opening (listed : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 1).take 6 = ["אלו", "מציאות", "שלו", "ואלו", "חייב", "להכריז"]) ∧
    ((announce true listed ≠ announce false listed ↔ listed = true) ∧ announce false true = false) := by
  refine ⟨by decide, ?_⟩
  cases listed <;> decide

theorem unaware (aware marked : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context21bp2.drop 0).take 4 = ["בדבר", "שיש", "בו", "סימן"] ∧
     (context21bp4.drop 0).take 6 = ["כי", "פליגי", "בדבר", "שאין", "בו", "סימן"] ∧
     (words.drop 7).take 1 = ["איתמר"]) ∧
    (effective true aware marked ≠ effective false aware marked ↔ aware = false ∧ marked = false) := by
  refine ⟨by decide, ?_⟩
  cases aware <;> cases marked <;> decide

end Talmud.FoundItemsAndUnnoticedLoss
