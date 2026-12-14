import VerifiedTalmud.Catalog
/-! 24b:5–6. A true flag marks produce that came about through a miracle. The speaker, Rav Mari son of Shmuel’s daughter, is not modeled here. False marks the stage after the fast alone and true the stage after the dream of Rabbi Elazar of Hagronya and the prayer. This is narrative order, not causation. -/
namespace Talmud.MiracleFlourAndDream
open Catalog

def paragraph5 : List String := ["אמר", "רב", "מרי", "ברה", "דבת", "שמואל", "אנא", "הוה", "קאימנא", "אגודא", "דנהר", "פפא", "חזאי", "למלאכי", "דאידמו", "למלחי", "דקא", "מייתי", "חלא", "ומלונהו", "לארבי", "והוה", "קמחא", "דסמידא", "אתו", "כולי", "עלמא", "למיזבן", "אמר", "להו", "מהא", "לא", "תיזבנון", "דמעשה", "נסים", "הוא", "למחר", "אתיין", "ארבי", "דחיטי", "דפרזינא"]
def paragraph6 : List String := ["רבא", "איקלע", "להגרוניא", "גזר", "תעניתא", "ולא", "אתא", "מיטרא", "אמר", "להו", "ביתו", "כולי", "עלמא", "בתעניתייכו", "למחר", "אמר", "להו", "מי", "איכא", "דחזא", "חילמא", "לימא", "אמר", "להו", "ר'", "אלעזר", "מהגרוניא", "לדידי", "אקריון", "בחלמי", "שלם", "טב", "לרב", "טב", "מריבון", "טב", "דמטוביה", "מטיב", "לעמיה", "אמר", "שמע", "מינה", "עת", "רצון", "היא", "מבעי", "רחמי", "בעי", "רחמי", "ואתי", "מיטרא"]

def words : List String := paragraph5 ++ paragraph6
abbrev buy (miracle : Bool) := !miracle
abbrev rained (afterPrayer : Bool) := afterPrayer

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 41).take 2 = ["רבא", "איקלע"]) else
  if p = «rabbi-elazar-of-hagronya» then decide ((words.drop 66).take 2 = ["אלעזר", "מהגרוניא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-of-hagronya» = true ∧
     (words.drop 30).take 6 = ["מהא", "לא", "תיזבנון", "דמעשה", "נסים", "הוא"]) ∧
    (buy m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-of-hagronya» = true ∧
     (words.drop 44).take 5 = ["גזר", "תעניתא", "ולא", "אתא", "מיטרא"] ∧
     (words.drop 88).take 4 = ["בעי", "רחמי", "ואתי", "מיטרא"]) ∧
    (rained a ≠ rained b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MiracleFlourAndDream
