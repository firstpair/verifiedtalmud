import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:13, 33b:18. Rav Pappa had appealed to Rabbi Shimon ben Elazar. Restrict Rabbi Akiva’s precedent to biblical impurity in one model and extend it to the rabbinic case in another. They agree about the loaf while leaving the extension to hands undecided. Rabbi Elazar reports Rabbi Hoshaya’s explanation. The challenge continues on the next page. For this first reply take the reference to meat as excluding a teruma setting. Even if Rabbi Yehoshua provides a third degree in that setting, the proposal fails this test. -/
namespace Talmud.TheThirdDegreeForOrdinaryFood
open Catalog

def paragraph13 : List String := ["דלמא", "הני", "מילי", "בטומאה", "דאורייתא", "אבל", "בדרבנן", "לא"]
def paragraph18 : List String := ["ולוקמה"]
def context33bp12 : List String := ["דתנן", "בו", "ביום", "דרש", "רבי", "עקיבא", "(ויקרא", "יא,", "לג)", "וכל", "כלי", "חרש", "וגו'", "יטמא", "טמא", "לא", "נאמר", "אלא", "יטמא", "לטמא", "אחרים", "לימד", "על", "ככר", "שני", "שהוא", "עושה", "שלישי", "בחולין"]
def context33bp5 : List String := ["אלא", "אמר", "רב", "פפא", "הכא", "בידים", "תחלות", "עסקינן", "ורבי", "שמעון", "בן", "אלעזר", "היא", "דתניא", "אין", "ידים", "תחלות", "לחולין", "רבי", "שמעון", "בן", "אלעזר", "אומר", "משום", "רבי", "מאיר", "ידים", "תחלות", "לחולין", "ושניות", "לתרומה"]
def context33bp14 : List String := ["אמר", "ר\"א", "א\"ר", "הושעיא", "הכא", "בחולין", "שנעשו", "על", "טהרת", "הקדש", "עסקינן", "ודלא", "כרבי", "יהושע", "דתניא", "רבי", "אליעזר", "אומר", "האוכל", "אוכל", "ראשון", "ראשון", "שני", "שני", "שלישי", "שלישי"]
def context33bp15 : List String := ["רבי", "יהושע", "אומר", "האוכל", "אוכל", "ראשון", "ושני", "שני", "שלישי", "שני", "לקדש", "ואין", "שני", "לתרומה"]
def context34ap1 : List String := ["בחולין", "שנעשו", "על", "טהרת", "תרומה", "ורבי", "יהושע", "לא", "ס\"ד", "דקתני", "בשר", "דאי", "בתרומה", "בשר", "מי", "איכא"]
def context33bp17 : List String := ["על", "טהרת", "תרומה", "אין", "על", "טהרת", "הקדש", "לא", "קסבר", "חולין", "שנעשו", "על", "טהרת", "הקדש", "לית", "בהו", "שלישי"]
def words : List String := paragraph13 ++ paragraph18

def transmit (biblical allowExtension : Bool) := biblical || allowExtension
def fits (terumaReading meat : Bool) := terumaReading && !meat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context33bp12.drop 4).take 2 = ["רבי", "עקיבא"]) else
  if p = «rav-pappa» then decide ((context33bp5.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((context33bp5.drop 8).take 4 = ["ורבי", "שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-elazar-unspecified-bavli» then decide ((context33bp14.drop 0).take 2 = ["אמר", "ר\"א"]) else
  if p = «rabbi-oshaya» then decide ((context33bp14.drop 3).take 1 = ["הושעיא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context33bp15.drop 0).take 2 = ["רבי", "יהושע"]) else
  false

theorem extension (biblical extra : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 0).take 8 = ["דלמא", "הני", "מילי", "בטומאה", "דאורייתא", "אבל", "בדרבנן", "לא"]) ∧
    ((transmit biblical true ≠ transmit biblical false ↔ biblical = false) ∧ transmit true extra = true) := by
  refine ⟨by decide, ?_⟩
  cases biblical <;> cases extra <;> decide

theorem meat (available : Bool) :
    (inPassage «rabbi-elazar-unspecified-bavli» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context34ap1.drop 9).take 2 = ["דקתני", "בשר"] ∧
     (context33bp17.drop 0).take 8 = ["על", "טהרת", "תרומה", "אין", "על", "טהרת", "הקדש", "לא"] ∧
     (words.drop 8).take 1 = ["ולוקמה"]) ∧
    (fits available true = false ∧ (fits available false ≠ fits available true ↔ available = true)) := by
  refine ⟨by decide, ?_⟩
  cases available <;> decide

end Talmud.TheThirdDegreeForOrdinaryFood
