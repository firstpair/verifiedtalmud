import VerifiedTalmud.Catalog
/-! 9b:20–21. Two in the passage of the poor leper and two in that of the wealthy one. Record the direction of the question as the paragraph states it. -/
namespace Talmud.FourLeftHands
open Catalog

def paragraph20 : List String := ["ואימא", "אדרבה", "מה", "כאן", "שמאלית", "אף", "בעלמא", "נמי", "שמאלית", "ארבעה", "שמאלית", "כתיבי", "תרי", "בעני", "ותרי", "בעשיר"]
def paragraph21 : List String := ["אמר", "ליה", "ר'", "ירמיה", "לרבי", "זירא", "על", "בהן", "ידו", "הימנית", "ועל", "בהן", "רגלו", "הימנית", "דכתיב", "(בשמן", "דמצורע", "עשיר)", "למה", "לי"]

def words : List String := paragraph20 ++ paragraph21
abbrev asks (p : Person) : Option Person := if p = «rabbi-yirmeyah» then some «rav-zera» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 19).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 2 = ["לרבי", "זירא"]) else
  false

theorem textualCase (poor rich : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 9).take 7 = ["ארבעה", "שמאלית", "כתיבי", "תרי", "בעני", "ותרי", "בעשיר"]) ∧
    (poor = 2 → rich = 2 → poor + rich = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 22).take 8 = ["על", "בהן", "ידו", "הימנית", "ועל", "בהן", "רגלו", "הימנית"]) ∧
    (asks «rabbi-yirmeyah» = some «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourLeftHands
