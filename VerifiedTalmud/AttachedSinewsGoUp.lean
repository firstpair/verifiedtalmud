import VerifiedTalmud.Catalog
/-! 90a:12–13. The flag says whether they remain attached to the flesh. Detached, they come down even from the top of the altar. -/
namespace Talmud.AttachedSinewsGoUp
open Catalog

def paragraph12 : List String := ["יכול", "אפילו", "פרשו", "ת\"ל", "(דברים", "יב,", "כז)", "ועשית", "עולותיך", "הבשר", "והדם"]
def paragraph13 : List String := ["אי", "בשר", "ודם", "יכול", "יחלוץ", "גידים", "ועצמות", "ויעלה", "בשר", "לגבי", "מזבח", "ת\"ל", "(ויקרא", "א,", "ט)", "והקטיר", "הכהן", "את", "הכל", "המזבחה", "הא", "כיצד", "מחוברין", "יעלו", "פרשו", "אפילו", "בראשו", "של", "מזבח", "ירדו"]

def words : List String := paragraph12 ++ paragraph13
abbrev burned2391 (attached : Bool) : Bool := attached

theorem textualCase  :
    ((words.drop 11).take 7 = ["אי", "בשר", "ודם", "יכול", "יחלוץ", "גידים", "ועצמות"]) ∧
    (burned2391 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 10 = ["הא", "כיצד", "מחוברין", "יעלו", "פרשו", "אפילו", "בראשו", "של", "מזבח", "ירדו"]) ∧
    (burned2391 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AttachedSinewsGoUp
