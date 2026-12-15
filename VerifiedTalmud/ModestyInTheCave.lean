import VerifiedTalmud.Catalog
/-! 62b:6–7. The first flag marks that he was pushed, the second that he stood up. When pushed he rose and left; then a serpent killed the Roman. The first flag marks that he could kill him, the second the modesty that Saul showed there. Though he could, he spared him because of that modesty. -/
namespace Talmud.ModestyInTheCave
open Catalog

def paragraph6 : List String := ["רבי", "אלעזר", "על", "לבית", "הכסא", "אתא", "ההוא", "פרסאה", "דחקיה", "קם", "ר'", "אלעזר", "ונפק", "אתא", "דרקונא", "שמטיה", "לכרכשיה", "קרי", "עליה", "רבי", "אלעזר", "(ישעיהו", "מג,", "ד)", "ואתן", "אדם", "תחתיך", "אל", "תקרי", "אדם", "אלא", "אדום:"]
def paragraph7 : List String := ["(שמואל", "א", "כד,", "יא)", "ואמר", "להרגך", "ותחס", "עליך"]

def words : List String := paragraph6 ++ paragraph7
abbrev yielded (pushed stood : Bool) : Bool := pushed && stood
abbrev spared (couldKill modest : Bool) : Bool := couldKill && modest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 4 = ["קם", "ר'", "אלעזר", "ונפק"]) ∧
    (yielded true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 36).take 4 = ["ואמר", "להרגך", "ותחס", "עליך"]) ∧
    (spared true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ModestyInTheCave
