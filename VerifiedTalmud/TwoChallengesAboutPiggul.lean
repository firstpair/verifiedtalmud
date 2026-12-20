import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 13b:7–8, 13b:10. In Ilfa’s exchange with Rav Padda about dipping a finger, the reply points to a difference in changed designation. Hold the other conditions of piggul fixed and compare a valid peace offering with an independently invalid sin offering. Following the report of Rabbi Yehoshua ben Levi and Reish Lakish’s challenge, Rabbi Yosei bar Ḥanina compares the roles of wrong place and wrong designation. Equal disqualifying force has the same effect on piggul. -/
namespace Talmud.TwoChallengesAboutPiggul
open Catalog

def paragraph7 : List String := ["וכי", "הכל", "משלמים", "למדו", "אי", "מה", "שלמים", "שלא", "לשמן", "אין", "מוציא", "מידי", "פיגול", "אף", "חטאת", "שלא", "לשמה", "אין", "מוציא", "מידי", "פיגול"]
def paragraph8 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "מרבויא", "דקראי", "קאתיא", "[ה\"ג", "מרבויא", "דקרא", "קאתי]"]
def paragraph10 : List String := ["וכי", "הכל", "משלמים", "למדו", "אי", "מה", "שלמים", "שלא", "לשמן", "אין", "מוציא", "מידי", "פיגול", "אף", "חטאת", "שלא", "לשמה", "אין", "מוציא", "מידי", "פיגול"]
def context13bp6 : List String := ["שמעה", "אילפא", "אמרה", "קמיה", "דרב", "פדא", "אמר", "כלום", "למדנו", "פיגול", "אלא", "משלמים", "מה", "שלמים", "אין", "טבילת", "אצבע", "מפגלת", "בהן", "אף", "חטאת", "אין", "טבילת", "אצבע", "מפגלת", "בהן"]
def context13bp9 : List String := ["אמר", "ריב\"ל", "בעליה", "זו", "שמעתי", "שטבילת", "אצבע", "מפגלת", "תהי", "בה", "רשב\"ל", "כלום", "למדו", "פיגול", "אלא", "משלמים", "מה", "שלמים", "אין", "טבילת", "אצבע", "מפגלת", "בהן", "אף", "חטאת", "אין", "טבילת", "אצבע", "מפגלת", "בהן"]
def context13bp11 : List String := ["אמר", "רבי", "יוסי", "ברבי", "חנינא", "אין", "הכל", "משלמים", "למדו", "הואיל", "וחוץ", "למקומו", "פוסל", "בשלמים", "ושלא", "לשמו", "פוסל", "בחטאת", "מה", "חוץ", "למקומו", "הפוסל", "בשלמים", "מוציא", "מידי", "פיגול", "אף", "שלא", "לשמו", "הפוסל", "בחטאת", "מוציאה", "מידי", "פיגול"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph10

def remains (late independentlyInvalid : Bool) := late && !independentlyInvalid

def inPassage (p : Person) : Bool :=
  if p = «ilfa» then decide ((context13bp6.drop 1).take 1 = ["אילפא"]) else
  if p = «rav-padda-zevachim» then decide ((context13bp6.drop 4).take 2 = ["דרב", "פדא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((context13bp9.drop 1).take 1 = ["ריב\"ל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context13bp9.drop 10).take 1 = ["רשב\"ל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context13bp11.drop 1).take 4 = ["רבי", "יוסי", "ברבי", "חנינא"]) else
  false

theorem notAllTheDetails (t : Bool) :
    (inPassage «ilfa» = true ∧
     inPassage «rav-padda-zevachim» = true ∧
     (context13bp6.drop 15).take 2 = ["טבילת", "אצבע"] ∧
     (words.drop 9).take 4 = ["אין", "מוציא", "מידי", "פיגול"] ∧
     (words.drop 26).take 3 = ["מרבויא", "דקראי", "קאתיא"]) ∧
    (remains t false ≠ remains t true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem sameRoleDifferentDefects (t place kind : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (context13bp11.drop 18).take 5 = ["מה", "חוץ", "למקומו", "הפוסל", "בשלמים"] ∧
     (words.drop 38).take 16 = ["מה", "שלמים", "שלא", "לשמן", "אין", "מוציא", "מידי", "פיגול", "אף", "חטאת", "שלא", "לשמה", "אין", "מוציא", "מידי", "פיגול"]) ∧
    (remains t place ≠ remains t kind ↔ t = true ∧ place ≠ kind) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases place <;> cases kind <;> decide

end Talmud.TwoChallengesAboutPiggul
