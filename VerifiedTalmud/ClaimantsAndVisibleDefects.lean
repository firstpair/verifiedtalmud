import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 36b:3, 36b:12. The objection to the report by Rav Yehuda from Rav distinguishes the possibility of discovery from having a claimant able to check the story. Rav Yirmeya bar Abba later corrects Giddul’s transmission about who testifies. Rav Ashi answers Ravina’s concern over the priest’s property. The evidential premise is voluntary deference despite an already obvious defect. Model only when that premise is present, independently of the general prohibition. -/
namespace Talmud.ClaimantsAndVisibleDefects
open Catalog

def paragraph3 : List String := ["התם", "כיון", "דאית", "ליה", "תובע", "מירתת"]
def paragraph12 : List String := ["הכא", "מכדי", "ידע", "דהאי", "מום", "מובהק", "הוא", "מ\"ט", "אתיוה", "קמיה", "רבנן", "משום", "כבודו", "דחכם", "על", "כבודו", "דחכם", "לא", "עביד", "איסורא", "עבד:"]
def context36ap18 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "נאמן", "הכהן", "לומר", "בכור", "זה", "נתן", "לי", "ישראל", "במומו", "מאי", "טעמא", "כל", "מילתא", "דעבידא", "לאיגלויי", "לא", "משקרי", "בה", "אינשי", "אמר", "רב", "אשי", "אף", "אנן", "נמי", "תנינא", "נאמן", "הכהן", "לומר", "הראיתי", "בכור", "זה", "ובעל", "מום", "הוא", "מאי", "טעמא", "לאו", "משום", "דאמרינן", "מילתא", "דעבידא", "לאיגלויי", "לא", "משקרי", "בה", "אינשי"]
def context36bp4 : List String := ["אמר", "ר'", "ירמיה", "בר", "אבא", "מנא", "ליה", "ליהודה", "הא", "אנא", "בגידול", "קבעתיה", "וגידול", "קבע", "בדידיה", "והכי", "א\"ל", "נאמן", "ישראל", "לומר", "בכור", "זה", "נתתי", "לכהן", "במומו"]
def context36bp9 : List String := ["ההוא", "שרוע", "דאתא", "לקמיה", "דרב", "אשי", "אמר", "למאי", "ניחוש", "ליה", "אי", "כהן", "הוא", "אי", "ישראל", "הוא", "הרי", "בכור", "ומומו", "עמו"]
def context36bp10 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ודלמא", "ישראל", "הוא", "ואמר", "רב", "יהודה", "אין", "רואין", "בכור", "ישראל", "אלא", "א\"כ", "כהן", "עמו"]
def context36bp2 : List String := ["סיפא", "ודאי", "מסייעא", "ליה", "מאיש", "פלוני", "הרי", "זה", "נאמן"]
def context36bp11 : List String := ["א\"ל", "הכי", "השתא", "התם", "נהי", "דקדשים", "בחוץ", "לא", "אכיל", "אממוניה", "דכהן", "חשיד"]
def words : List String := paragraph3 ++ paragraph12

def deterrent (identifiable claimant : Bool) := identifiable && claimant
def surprising (obvious deferred : Bool) := obvious && deferred

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context36ap18.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((context36ap18.drop 4).take 3 = ["אמר", "רב", "נאמן"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((context36bp4.drop 2).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «giddul-bekhorot-36b» then decide ((context36bp4.drop 10).take 1 = ["בגידול"]) else
  if p = «rav-ashi» then decide ((context36bp9.drop 4).take 2 = ["דרב", "אשי"]) else
  if p = «ravina-(i)» then decide ((context36bp10.drop 1).take 1 = ["רבינא"]) else
  false

theorem challenge (named : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «giddul-bekhorot-36b» = true ∧
     (context36bp2.drop 4).take 5 = ["מאיש", "פלוני", "הרי", "זה", "נאמן"] ∧
     (words.drop 0).take 6 = ["התם", "כיון", "דאית", "ליה", "תובע", "מירתת"]) ∧
    (deterrent named true ≠ deterrent named false ↔ named = true) := by
  refine ⟨by decide, ?_⟩
  cases named <;> decide

theorem respect (clear consulted : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context36bp11.drop 9).take 3 = ["אממוניה", "דכהן", "חשיד"] ∧
     (words.drop 7).take 6 = ["מכדי", "ידע", "דהאי", "מום", "מובהק", "הוא"] ∧
     (words.drop 17).take 3 = ["משום", "כבודו", "דחכם"]) ∧
    (surprising clear consulted = true ↔ clear = true ∧ consulted = true) := by
  refine ⟨by decide, ?_⟩
  cases clear <;> cases consulted <;> decide

end Talmud.ClaimantsAndVisibleDefects
