import VerifiedTalmud.Catalog
/-! 40b:9–10, 40b:14, 40b:21. The surface readings require retained status on loan and loss on return. Rabbi Yoḥanan divides authorship. Rabba limits the borrower’s power to establish status, while Rav Pappa preserves the original owner’s name during the loan. Test the latter exception. For fatal goring compare Rav’s defense of compulsion with Shmuel’s focus on the prohibited act. The altar exclusion here concerns goring alone. Restrict the baraita’s contrast between voluntary and compelled goring to execution. It then holds under either altar ruling, leaving the sacrifice question open. -/
namespace Talmud.TwoCustodiesAndTwoSanctions
open Catalog

def paragraph9 : List String := ["הועד", "בבית", "שואל", "והחזירו", "לבעלים", "בעלים", "משלמין", "חצי", "נזק", "ושואל", "פטור", "מכלום"]
def paragraph10 : List String := ["סיפא", "רשות", "משנה", "רישא", "רשות", "אינה", "משנה"]
def paragraph14 : List String := ["שור", "האצטדין", "אינו", "חייב", "מיתה", "[וכו']:", "איבעיא", "להו", "מהו", "לגבי", "מזבח"]
def paragraph21 : List String := ["לא", "לקטלא"]
def context40bp11 : List String := ["א\"ר", "יוחנן", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]
def context40bp12 : List String := ["רבה", "אמר", "מדרישא", "רשות", "אינה", "משנה", "סיפא", "נמי", "רשות", "אינה", "משנה", "וסיפא", "היינו", "טעמא", "משום", "דא\"ל", "לאו", "כל", "כמינך", "דמייעדת", "ליה", "לתוראי"]
def context40bp13 : List String := ["רב", "פפא", "אמר", "מדסיפא", "רשות", "משנה", "רישא", "נמי", "רשות", "משנה", "ורישא", "היינו", "טעמא", "משום", "דכל", "מקום", "שהולך", "שם", "בעליו", "עליו:"]
def context40bp15 : List String := ["רב", "אמר", "כשר", "ושמואל", "אמר", "פסול", "רב", "אמר", "כשר", "אנוס", "הוא", "ושמואל", "אמר", "פסול", "הרי", "נעבד", "בו", "עבירה"]
def context40bp20 : List String := ["קתני", "מיהת", "רובע", "עשה", "בו", "אונס", "כרצון", "נוגח", "לא", "עשה", "בו", "אונס", "כרצון", "למאי", "הלכתא", "לאו", "לקרבן"]
def context40bp22 : List String := ["הכי", "נמי", "מסתברא", "דאי", "אמרת", "לקרבן", "נוגח", "לא", "עשה", "בו", "אונס", "כרצון", "לאו", "אונס", "דידיה", "כתיב", "ולאו", "רצון", "דידיה", "כתיב", "אלא", "לאו", "לקטלא:"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph14 ++ paragraph21

def changeRemoves (change special : Bool) := change && !special
def barred (altar shamuel forced : Bool) := !forced || (altar && shamuel)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context40bp11.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbah-b-nachmani» then decide ((context40bp12.drop 0).take 2 = ["רבה", "אמר"]) else
  if p = «rav-pappa» then decide ((context40bp13.drop 0).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav» then decide ((context40bp15.drop 0).take 3 = ["רב", "אמר", "כשר"]) else
  if p = «shmuel-(amora)» then decide ((context40bp15.drop 3).take 3 = ["ושמואל", "אמר", "פסול"]) else
  false

theorem readings (change : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 7 = ["בעלים", "משלמין", "חצי", "נזק", "ושואל", "פטור", "מכלום"] ∧
     (words.drop 12).take 7 = ["סיפא", "רשות", "משנה", "רישא", "רשות", "אינה", "משנה"]) ∧
    (¬ (changeRemoves change false = false ∧ changeRemoves change false = true) ∧ changeRemoves true true = false ∧ changeRemoves true false = true) := by
  refine ⟨by decide, ?_⟩
  cases change <;> decide

theorem arena (forced : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 19).take 5 = ["שור", "האצטדין", "אינו", "חייב", "מיתה"] ∧
     (words.drop 27).take 3 = ["מהו", "לגבי", "מזבח"]) ∧
    (barred true true forced ≠ barred true false forced ↔ forced = true) := by
  refine ⟨by decide, ?_⟩
  cases forced <;> decide

theorem reading (view : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context40bp20.drop 13).take 4 = ["למאי", "הלכתא", "לאו", "לקרבן"] ∧
     (context40bp22.drop 20).take 3 = ["אלא", "לאו", "לקטלא:"] ∧
     (words.drop 30).take 2 = ["לא", "לקטלא"]) ∧
    (barred false view true = false ∧ barred false view false = true ∧ barred true view true = view) := by
  refine ⟨by decide, ?_⟩
  cases view <;> decide

end Talmud.TwoCustodiesAndTwoSanctions
