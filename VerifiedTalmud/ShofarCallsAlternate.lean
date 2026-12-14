import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16b:14–15. Code the two calls of the attendant as false and true, alternating from one blessing to the next. A true flag marks the occasions on which Rabbi Yehuda holds that Remembrances and Shofarot are said. Rabbi Adda of Yafo explains that a fast day is not among them. -/
namespace Talmud.ShofarCallsAlternate
open Catalog

def paragraph14 : List String := ["וחזן", "הכנסת", "אומר", "הריעו", "בני", "אהרן", "הריעו", "ואומר", "מי", "שענה", "את", "אבותינו", "על", "ים", "סוף", "הוא", "יענה", "אתכם", "וישמע", "בקול", "צעקתכם", "היום", "הזה", "והם", "מריעין", "ותוקעין", "ומריעין", "וכן", "בכל", "ברכה", "וברכה", "באחת", "אומר", "תקעו", "ובאחת", "אומר", "הריעו", "עד", "שיגמור", "את", "הברכות", "כולן", "וכך", "הנהיג", "ר'", "חלפתא", "בצפורי", "ור'", "חנניה", "בן", "תרדיון", "בסיכני", "וכשבא", "דבר", "אצל", "חכמים", "אמרו", "לא", "היו", "נוהגין", "כן", "אלא", "בשערי", "מזרח", "ובהר", "הבית:"]
def paragraph15 : List String := ["ר'", "יהודה", "אומר", "לא", "היה", "צריך", "לומר", "זכרונות", "כו':", "א\"ר", "אדא", "דמן", "יפו", "מאי", "טעמא", "דר'", "יהודה", "לפי", "שאין", "אומרים", "זכרונות", "ושופרות"]

def words : List String := paragraph14 ++ paragraph15
abbrev call (second : Bool) := second
abbrev recited (occasion : Bool) := occasion

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-of-yafo» then decide ((words.drop 76).take 3 = ["אדא", "דמן", "יפו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 67).take 5 = ["יהודה", "אומר", "לא", "היה", "צריך"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-adda-of-yafo» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 6 = ["באחת", "אומר", "תקעו", "ובאחת", "אומר", "הריעו"]) ∧
    (call a ≠ call b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-adda-of-yafo» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 83).take 5 = ["לפי", "שאין", "אומרים", "זכרונות", "ושופרות"]) ∧
    (recited o = false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ShofarCallsAlternate
