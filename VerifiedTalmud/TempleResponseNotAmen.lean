import VerifiedTalmud.Catalog
/-! 16b:8–10. A true value stands for the longer response used in the Temple and a false value for amen. The flags record the eastern gates and the Temple Mount. A town such as Sepphoris or Sikhnin is neither. -/
namespace Talmud.TempleResponseNotAmen
open Catalog

def paragraph8 : List String := ["ואלא", "במקדש", "מהו", "אומר", "ברוך", "ה'", "אלהים", "אלהי", "ישראל", "מן", "העולם", "ועד", "העולם", "ברוך", "גואל", "ישראל", "והן", "עונין", "אחריו", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד", "וחזן", "הכנסת", "אומר", "להם", "תקעו", "הכהנים", "בני", "אהרן", "תקעו"]
def paragraph9 : List String := ["וחוזר", "ואומר", "מי", "שענה", "את", "אברהם", "בהר", "המוריה", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "ברוך", "ה'", "אלהי", "ישראל", "זוכר", "הנשכחות", "והם", "עונים", "אחריו", "בשכמל\"ו", "וחזן", "הכנסת", "אומר", "להם", "הריעו", "הכהנים", "בני", "אהרן", "הריעו", "וכו'", "וכן", "בכל", "ברכה", "וברכה", "באחת", "אומר", "תקעו", "ובאחת", "אומר", "הריעו", "עד", "שגומר", "את", "כולן"]
def paragraph10 : List String := ["וכך", "הנהיג", "ר'", "חלפתא", "בצפורי", "ור'", "חנניה", "בן", "תרדיון", "בסיכני", "וכשבא", "דבר", "לפני", "חכמים", "אמרו", "לא", "היו", "נוהגין", "כן", "אלא", "בשערי", "מזרח", "ובהר", "הבית"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev templeResponse (temple : Bool) := temple
abbrev practiced (eastGate templeMount : Bool) := eastGate || templeMount

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 39).take 1 = ["אברהם"]) else
  if p = «rabbi-hananyah-b-teradyon» then decide ((words.drop 90).take 3 = ["חנניה", "בן", "תרדיון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 16).take 9 = ["והן", "עונין", "אחריו", "ברוך", "שם", "כבוד", "מלכותו", "לעולם", "ועד"]) ∧
    (templeResponse a ≠ templeResponse b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (e t : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «rabbi-hananyah-b-teradyon» = true ∧
     (words.drop 99).take 9 = ["לא", "היו", "נוהגין", "כן", "אלא", "בשערי", "מזרח", "ובהר", "הבית"]) ∧
    (practiced e t = false ↔ e = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases t <;> decide

end Talmud.TempleResponseNotAmen
