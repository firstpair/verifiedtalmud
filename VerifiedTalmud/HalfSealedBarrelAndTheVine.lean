import VerifiedTalmud.Catalog
/-! 105a:12–15. The flags mark that sediments sealed the hole and that a vine plug was smeared with clay. Either one protects; a vine without clay does not. The flags mark that a plug stays in place without clay and that half the hole is sealed. The vine does not stay without clay, so the mishna does not settle the case of a seal that stays. -/
namespace Talmud.HalfSealedBarrelAndTheVine
open Catalog

def paragraph12 : List String := ["ואמר", "רבא", "הרי", "אמרו", "חבית", "שניקבה", "וסתמוה", "שמרים", "הצילוה", "בעי", "רבא", "אגף", "חציה", "מהו"]
def paragraph13 : List String := ["א\"ל", "רב", "יימר", "לרב", "אשי", "לאו", "משנתנו", "היא", "זו", "דתנן", "חבית", "שניקבה", "וסתמוה", "שמרים", "הצילוה", "פקקה", "בזמורה", "עד", "שימרח", "היו", "בה", "שתים", "עד", "שימרח", "מן", "הצדדים", "ובין", "זמורה", "לחבירתה"]
def paragraph14 : List String := ["טעמא", "דמרח", "הא", "לא", "מרח", "לא", "אמאי", "ותיהוי", "כי", "אגף", "חציה"]
def paragraph15 : List String := ["אמרי", "הכי", "השתא", "התם", "אי", "לא", "מרח", "לא", "קאי", "אגף", "חציה", "במידי", "דקאי", "קאי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev protects (sediments vineSmeared : Bool) : Bool := sediments || vineSmeared
abbrev comparable (staysWithoutClay halfSealed : Bool) : Bool := staysWithoutClay && halfSealed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 5 = ["ואמר", "רבא", "הרי", "אמרו", "חבית"]) else
  if p = «rav-yeimar» then decide ((words.drop 15).take 3 = ["רב", "יימר", "לרב"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["יימר", "לרב", "אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 5 = ["חבית", "שניקבה", "וסתמוה", "שמרים", "הצילוה"]) ∧
    (protects true v = true ∧ (protects false v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yeimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 58).take 5 = ["אי", "לא", "מרח", "לא", "קאי"]) ∧
    (comparable false h = false ∧ comparable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HalfSealedBarrelAndTheVine
