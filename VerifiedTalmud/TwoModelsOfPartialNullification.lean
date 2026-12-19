import VerifiedTalmud.Catalog
/-! 69a:1, 69a:2. In Rabbi Natan’s report assume the father already acted and the betrothed died before hearing. Beit Shammai allow the father to address the remaining part and Beit Hillel do not. Test only that branch. Represent severing as removing one component entirely and weakening as reducing both components equally. The scale is illustrative. Only the former leaves the husband’s component intact for the second act. -/
namespace Talmud.TwoModelsOfPartialNullification
open Catalog

def paragraph1 : List String := ["שמע", "אביה", "והפר", "לה", "ולא", "הספיק", "הבעל", "לשמוע", "עד", "שמת", "חוזר", "האב", "ומפר", "חלקו", "של", "בעל", "א\"ר", "נתן", "הן", "הן", "דברי", "ב\"ש", "ב\"ה", "אומרים", "אין", "יכול", "להפר"]
def paragraph2 : List String := ["ש\"מ", "לב\"ש", "מיגז", "גייז", "לב\"ה", "מקלש", "קליש", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2
def context69ap1 : List String := ["שמע", "אביה", "והפר", "לה", "ולא", "הספיק", "הבעל", "לשמוע", "עד", "שמת", "חוזר", "האב", "ומפר", "חלקו", "של", "בעל", "א\"ר", "נתן", "הן", "הן", "דברי", "ב\"ש", "ב\"ה", "אומרים", "אין", "יכול", "להפר"]
def mayComplete (severed heardByHusband : Bool) := severed && !heardByHusband
def remnant (severed : Bool) := if severed then (0,2) else (1,1)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context69ap1.drop 16).take 2 = ["א\"ר", "נתן"]) else
  false

theorem afterDeath  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 10).take 6 = ["חוזר", "האב", "ומפר", "חלקו", "של", "בעל"]) ∧
    (mayComplete true false = true ∧ mayComplete false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem shapeOfRemainder (s : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 28).take 6 = ["לב\"ש", "מיגז", "גייז", "לב\"ה", "מקלש", "קליש"]) ∧
    ((remnant s).1 + (remnant s).2 = 2 ∧ ((remnant s).2 = 2 ↔ mayComplete s false = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoModelsOfPartialNullification
