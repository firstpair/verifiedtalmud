import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26b:13. The hypothetical reading put to Ravina would count the owner in the next Jubilee cycle as another redeemer. It differs from Rabbi Eliezer’s strict reading exactly for the returning owner in that cycle. An actual third party satisfies the other-redeemer condition on either reading in every cycle. Only an owner can make the choice of cycle matter. -/
namespace Talmud.ASecondJubileeAndAnotherRedeemer
open Catalog

def words : List String := ["איכא", "דאמרי", "ר'", "אליעזר", "אומר", "גאלה", "ביובל", "שני", "אינה", "יוצאה", "לכהנים", "ביובל", "א\"ל", "רבינא", "לרב", "אשי", "אף", "אנן", "נמי", "תנינא", "ר'", "אליעזר", "אומר", "אין", "הכהנים", "נכנסין", "לתוכה", "עד", "שיגאלנה", "אחר", "א\"ל", "אי", "ממתני'", "ה\"א", "בעלים", "ביובל", "שני", "כאחר", "דמו", "קמ\"ל:"]

def asAnother (other later : Bool) := other || later

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 1 = ["אליעזר"]) else
  if p = «rav-ashi» then decide ((words.drop 14).take 2 = ["לרב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 12).take 4 = ["א\"ל", "רבינא", "לרב", "אשי"]) else
  false

theorem textualCase (other later : Bool) :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 34).take 5 = ["בעלים", "ביובל", "שני", "כאחר", "דמו"]) ∧
    (asAnother other later ≠ other ↔ other = false ∧ later = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases other <;> cases later <;> decide

theorem consequence (other : Bool) :
    (participant «ravina-(i)» = true) ∧
    ((inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 23).take 7 = ["אין", "הכהנים", "נכנסין", "לתוכה", "עד", "שיגאלנה", "אחר"]) ∧
    (asAnother other false = asAnother other true ↔ other = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases other <;> decide

end Talmud.ASecondJubileeAndAnotherRedeemer
