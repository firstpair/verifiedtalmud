import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 55b:3–4, 55b:5, 55b:7. Treat transfer to a responsible shepherd as replacing the owner. Without that transfer, either exposure to heat or entrusting to an incapable guardian suffices here for liability. For the first opinion take the prior and subsequent values of the same se’a plot. Contrast the gain from an accidental fall with the diminution from ordinary entry. Leave Rabbi Shimon’s ripe-fruit exception separate. Rav Mani bar Patish relates the light standard to Rabbi Yehuda. A later teaching attributed either to Rabbi Elazar or to a baraita explains special treatment for Tooth and Foot. Both readings use the ordinary wind test here. -/
namespace Talmud.TheFlockAndTheGarden
open Catalog

def paragraph3 : List String := ["הניחה", "בחמה", "או", "שמסרה", "לחרש", "שוטה", "וקטן", "ויצאה", "והזיקה", "חייב"]
def paragraph4 : List String := ["מסרה", "לרועה", "נכנס", "הרועה", "תחתיו"]
def paragraph5 : List String := ["נפלה", "לגינה", "ונהנית", "משלמת", "מה", "שנהנית", "ירדה", "כדרכה", "והזיקה", "משלמת", "מה", "שהזיקה", "כיצד", "משלמת", "מה", "שהזיקה", "שמין", "בית", "סאה", "באותה", "שדה", "כמה", "היתה", "יפה", "וכמה", "היא", "יפה"]
def paragraph7 : List String := ["גמ׳", "ת\"ר", "איזהו", "כראוי", "ואיזהו", "שלא", "כראוי", "דלת", "שיכולה", "לעמוד", "ברוח", "מצויה", "זהו", "כראוי", "שאינה", "יכולה", "לעמוד", "ברוח", "מצויה", "זהו", "שלא", "כראוי"]
def context55bp6 : List String := ["ר'", "שמעון", "אומר", "אכלה", "פירות", "גמורים", "משלמת", "פירות", "גמורים", "אם", "סאה", "סאה", "אם", "סאתים", "סאתים:"]
def context55bp8 : List String := ["א\"ר", "מני", "בר", "פטיש", "מאן", "תנא", "מועד", "דסגי", "ליה", "בשמירה", "פחותה", "ר\"י", "היא", "דתנן", "קשרו", "בעליו", "במוסירה", "ונעל", "לפניו", "כראוי", "ויצא", "והזיק", "אחד", "תם", "ואחד", "מועד", "חייב", "דברי", "ר\"מ"]
def context55bp10 : List String := ["אפילו", "תימא", "ר\"מ", "שאני", "שן", "ורגל", "דהתורה", "מיעטה", "בשמירתן", "דאמר", "ר'", "אלעזר", "ואמרי", "לה", "במתניתא", "תנא", "ארבעה", "דברים", "התורה", "מיעטה", "בשמירתן", "ואלו", "הן", "בור", "ואש", "שן", "ורגל"]
def context55bp1 : List String := ["מתני׳", "הכונס", "צאן", "לדיר", "ונעל", "בפניה", "כראוי", "ויצאה", "והזיקה", "פטור", "לא", "נעל", "בפניה", "כראוי", "ויצאה", "והזיקה", "חייב"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph7

def answerable (shepherd sun incapable : Bool) := !shepherd && (sun || incapable)
def charge (fell : Bool) (gain prior afterValue : Nat) := if fell then gain else prior - afterValue
def adequate (resistsUsual _resistsRare : Bool) := resistsUsual

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context55bp6.drop 0).take 3 = ["ר'", "שמעון", "אומר"]) else
  if p = «rav-mani-b-patish» then decide ((context55bp8.drop 0).take 4 = ["א\"ר", "מני", "בר", "פטיש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context55bp8.drop 11).take 2 = ["ר\"י", "היא"]) else
  if p = «rabbi-elazar-unspecified-bavli» then decide ((context55bp10.drop 9).take 3 = ["דאמר", "ר'", "אלעזר"]) else
  false

theorem keeper (hot unable : Bool) :
    ((words.drop 0).take 7 = ["הניחה", "בחמה", "או", "שמסרה", "לחרש", "שוטה", "וקטן"] ∧
     (words.drop 10).take 5 = ["מסרה", "לרועה", "נכנס", "הרועה", "תחתיו"]) ∧
    ((answerable false hot unable = true ↔ hot = true ∨ unable = true) ∧ answerable true hot unable = false) := by
  refine ⟨by decide, ?_⟩
  cases hot <;> cases unable <;> decide

theorem garden (gain prior now : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 6 = ["נפלה", "לגינה", "ונהנית", "משלמת", "מה", "שנהנית"] ∧
     (words.drop 31).take 5 = ["שמין", "בית", "סאה", "באותה", "שדה"]) ∧
    (charge true gain prior now < charge false gain prior now ↔ now + gain < prior) := by
  refine ⟨by decide, ?_⟩
  simp [charge] <;> omega

theorem wind (usual rare : Bool) :
    (inPassage «rav-mani-b-patish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-unspecified-bavli» = true ∧
     (context55bp10.drop 12).take 4 = ["ואמרי", "לה", "במתניתא", "תנא"] ∧
     (context55bp1.drop 4).take 6 = ["ונעל", "בפניה", "כראוי", "ויצאה", "והזיקה", "פטור"] ∧
     (words.drop 49).take 7 = ["דלת", "שיכולה", "לעמוד", "ברוח", "מצויה", "זהו", "כראוי"]) ∧
    (adequate usual true = adequate usual false ∧ (adequate usual rare = true ↔ usual = true)) := by
  refine ⟨by decide, ?_⟩
  cases usual <;> cases rare <;> decide

end Talmud.TheFlockAndTheGarden
