import VerifiedTalmud.Catalog
/-! 4a:3–4. The two anecdotes pair a habitual expression with a verse. The comparison tests the pairings without inferring ancestry from speech. -/
namespace Talmud.TwoSayingsAboutTribalOrigins
open Catalog

def paragraph3 : List String := ["ההוא", "דאמר", "דונו", "דיני", "אמרי", "שמע", "מינה", "מדן", "קאתי", "דכתיב", "(בראשית", "מט,", "טז)", "דן", "ידין", "עמו", "כאחד", "שבטי", "ישראל"]
def paragraph4 : List String := ["ההוא", "דהוה", "קא", "אזיל", "ואמר", "אכיף", "ימא", "אסיסני", "ביראתא", "בדקו", "ואשכחוהו", "דמזבולן", "קאתי", "דכתיב", "(בראשית", "מט,", "יג)", "זבולון", "לחוף", "ימים", "ישכון:"]

def words : List String := paragraph3 ++ paragraph4
abbrev dan2078 (judgment shore : Bool) := judgment && !shore
abbrev coast2078 (judgment shore : Bool) := shore && !judgment

def inPassage (p : Person) : Bool :=
  if p = «dan» then decide ((words.drop 13).take 1 = ["דן"]) else
  if p = «zevulun» then decide ((words.drop 36).take 1 = ["זבולון"]) else
  false

theorem textualCase (j s : Bool) :
    (inPassage «dan» = true ∧
     (words.drop 2).take 2 = ["דונו", "דיני"] ∧
     (words.drop 7).take 2 = ["מדן", "קאתי"] ∧
     (words.drop 13).take 3 = ["דן", "ידין", "עמו"]) ∧
    (dan2078 j s = true ↔ j = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases s <;> decide

theorem consequence (j s : Bool) :
    (inPassage «zevulun» = true ∧
     (words.drop 24).take 2 = ["אכיף", "ימא"] ∧
     (words.drop 30).take 2 = ["דמזבולן", "קאתי"] ∧
     (words.drop 36).take 4 = ["זבולון", "לחוף", "ימים", "ישכון:"]) ∧
    (dan2078 j s ≠ coast2078 j s ↔ j ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases s <;> decide

end Talmud.TwoSayingsAboutTribalOrigins
