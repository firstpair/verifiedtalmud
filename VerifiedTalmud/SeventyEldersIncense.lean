import VerifiedTalmud.Catalog
/-! 76b:12. Seventy. Censer. -/
namespace Talmud.SeventyEldersIncense
open Catalog

def words : List String := ["מאי", "ואני", "באתי", "בדבריך", "היינו", "דכתיב", "(יחזקאל", "ח,", "יא)", "ושבעים", "איש", "מזקני", "[בית]", "ישראל", "ויאזניהו", "בן", "שפן", "עומד", "בתוכם", "עומדים", "לפניהם", "ואיש", "מקטרתו", "בידו", "ועתר", "ענן", "הקטורת", "עולה", "(יחזקאל", "ח,", "ג)", "וישלח", "תבנית", "יד", "ויקחני", "בציצת", "ראשי", "ותשא", "אותי", "רוח", "בין", "הארץ", "ובין", "השמים", "ותבא", "אותי", "ירושלימה", "במראות", "אלהים", "אל", "פתח", "שער", "הפנימית", "הפונה", "צפונה", "אשר"]

abbrev elders5124 : Nat := 70

theorem textualCase  :
    ((words.drop 9).take 5 = ["ושבעים", "איש", "מזקני", "[בית]", "ישראל"]) ∧
    (elders5124 = 70) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["ואיש", "מקטרתו", "בידו"]) ∧
    (elders5124 = 70) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeventyEldersIncense
