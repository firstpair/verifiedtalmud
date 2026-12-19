import VerifiedTalmud.Catalog
/-! 90a:1–2. The flag says whether unwitting. Not. -/
namespace Talmud.ImpureTerumaRepayment
open Catalog

def paragraph1 : List String := ["ואוכלת", "בגינו", "תרומה", "בתרומה", "דרבנן", "ת\"ש", "אכל", "תרומה", "טמאה", "משלם", "חולין", "טהורים", "שילם", "חולין", "טמאים", "סומכוס", "אומר", "משום", "ר'", "מאיר", "בשוגג", "תשלומיו", "תשלומין", "במזיד", "אין", "תשלומיו", "תשלומין", "וחכמים", "אומרים", "אחד", "זה", "ואחד", "זה", "תשלומיו", "תשלומין", "וחוזר", "ומשלם", "חולין", "טהורין"]
def paragraph2 : List String := ["והוינן", "בה", "במזיד", "אין", "תשלומיו", "תשלומין", "תבא", "עליו", "ברכה", "דאכל", "מיניה", "מידי", "דלא", "קחזי", "ליה", "בימי", "טומאתו", "וקא", "משלם", "מידי", "דקחזי", "ליה", "בימי", "טומאתו"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid5570 (unwitting : Bool) : Bool := unwitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 3 = ["בשוגג", "תשלומיו", "תשלומין"]) ∧
    (valid5570 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 4 = ["במזיד", "אין", "תשלומיו", "תשלומין"]) ∧
    (valid5570 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureTerumaRepayment
