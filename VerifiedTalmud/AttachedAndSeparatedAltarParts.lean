import VerifiedTalmud.Catalog
/-! 86a:2–4. Distinguish initial ascent in the first reading from returning partially burnt material. False in the restoration test denotes bones or sinews. Compare the readings on the same ancillary part. Rabbi requires attachment even at the top of the altar. -/
namespace Talmud.AttachedAndSeparatedAltarParts
open Catalog

def paragraph2 : List String := ["מאן", "תנא", "דשמעת", "ליה", "דאמר", "פירשו", "ירדו", "רבי", "היא", "דתניא", "(ויקרא", "א,", "ט)", "והקטיר", "הכהן", "את", "הכל", "המזבחה", "לרבות", "העצמות", "והגידין", "והקרנים", "והטלפים", "אפילו", "פירשו"]
def paragraph3 : List String := ["ואלא", "מה", "אני", "מקיים", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם", "לומר", "לך", "עיכולי", "עולה", "אתה", "מחזיר", "ואי", "אתה", "מחזיר", "עיכולי", "גידין", "ועצמות"]
def paragraph4 : List String := ["רבי", "אומר", "כתוב", "אחד", "אומר", "והקטיר", "הכהן", "את", "הכל", "המזבחה", "ריבה", "וכתוב", "אחד", "אומר", "ועשית", "עולותיך", "הבשר", "והדם", "מיעט", "הא", "כיצד", "מחוברין", "יעלו", "פירשו", "אפי'", "הן", "בראש", "המזבח", "ירדו:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev ascend (rabbi attached : Bool) := !rabbi || attached
abbrev restore (flesh : Bool) := flesh

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 1 = ["רבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 7 = ["לרבות", "העצמות", "והגידין", "והקרנים", "והטלפים", "אפילו", "פירשו"] ∧
     (words.drop 38).take 10 = ["עיכולי", "עולה", "אתה", "מחזיר", "ואי", "אתה", "מחזיר", "עיכולי", "גידין", "ועצמות"]) ∧
    (ascend false a = true ∧ restore false = false ∧ restore true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 48).take 5 = ["רבי", "אומר", "כתוב", "אחד", "אומר"] ∧
     (words.drop 69).take 8 = ["מחוברין", "יעלו", "פירשו", "אפי'", "הן", "בראש", "המזבח", "ירדו:"]) ∧
    (ascend true a ≠ ascend false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AttachedAndSeparatedAltarParts
