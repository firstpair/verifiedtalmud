import VerifiedTalmud.Catalog
/-! 61a:10. For an agent calling the wrong animal tenth, compare the ninth and the eleventh. Rav Pappi reports Rava’s distinction. Rav Pappa rejects even the earlier designation. Only the ninth separates their decisions. Within the four combinations, a positive decision determines both the teacher and the error. A negative decision is compatible with either error in Rav Pappa’s account. -/
namespace Talmud.PappiAndTheAgentsCountingError
open Catalog

def words : List String := ["איתמר", "האומר", "לשלוחו", "צא", "ועשר", "עלי", "רב", "פפי", "משמיה", "דרבא", "אמר", "קרא", "לתשיעי", "עשירי", "קדוש", "ולאחד", "עשר", "עשירי", "אינו", "קדוש", "ורב", "פפא", "אמר", "אפילו", "קרא", "לתשיעי", "עשירי", "אינו", "קדוש", "דאמר", "ליה", "לתקוני", "שדרתיך", "ולא", "לעוותי"]

def accepted (early pappi : Bool) := early && pappi

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 6).take 2 = ["רב", "פפי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["דרבא"]) else
  if p = «rav-pappa» then decide ((words.drop 21).take 1 = ["פפא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 11).take 4 = ["קרא", "לתשיעי", "עשירי", "קדוש"] ∧
     (words.drop 15).take 5 = ["ולאחד", "עשר", "עשירי", "אינו", "קדוש"] ∧
     (words.drop 23).take 6 = ["אפילו", "קרא", "לתשיעי", "עשירי", "אינו", "קדוש"]) ∧
    (accepted e true ≠ accepted e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e p : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 4 = ["לתקוני", "שדרתיך", "ולא", "לעוותי"] ∧
     (words.drop 6).take 4 = ["רב", "פפי", "משמיה", "דרבא"]) ∧
    ((accepted e p = true ↔ e = true ∧ p = true) ∧ accepted e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

end Talmud.PappiAndTheAgentsCountingError
