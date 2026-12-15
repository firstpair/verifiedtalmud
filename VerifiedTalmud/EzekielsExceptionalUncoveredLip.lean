import VerifiedTalmud.Catalog
/-! 15a:3. The special instruction removes the usual requirement in this model. The contrast supplies the ordinary obligation for mourners. Only this source of duty is modeled. -/
namespace Talmud.EzekielsExceptionalUncoveredLip
open Catalog

def words : List String := ["אבל", "חייב", "בעטיפת", "הראש", "מדקאמר", "ליה", "רחמנא", "ליחזקאל", "(יחזקאל", "כד,", "יז)", "ולא", "תעטה", "על", "שפם", "מכלל", "דכולי", "עלמא", "מיחייבי"]

abbrev wrapHead (mourning exceptionalCommand : Bool) := mourning && !exceptionalCommand

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 7).take 1 = ["ליחזקאל"]) else
  false

theorem textualCase  :
    (inPassage «ezekiel» = true ∧
     (words.drop 11).take 4 = ["ולא", "תעטה", "על", "שפם"]) ∧
    (wrapHead true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 0).take 4 = ["אבל", "חייב", "בעטיפת", "הראש"] ∧
     (words.drop 15).take 4 = ["מכלל", "דכולי", "עלמא", "מיחייבי"]) ∧
    (wrapHead m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.EzekielsExceptionalUncoveredLip
