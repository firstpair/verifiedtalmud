import VerifiedTalmud.Catalog
/-! 69a:1–2. The flags mark a clean examination at the beginning of the days, one at the end, and Rav’s view. Rabbi Ḥanina requires both; no view counts without the beginning. Plain Rabbi Ḥanina is taken as Rabbi Ḥanina bar Ḥama. The same flags. On Rav’s view the beginning suffices even without the end. -/
namespace Talmud.BeginningWithoutTheEnd
open Catalog

def paragraph1 : List String := ["לרבי", "אליעזר", "מהו", "תחלתן", "וסופן", "בעינן", "והכא", "תחלתן", "איכא", "סופן", "ליכא", "או", "דילמא", "תחלתן", "אף", "על", "גב", "שאין", "סופן"]
def paragraph2 : List String := ["אמר", "רב", "היא", "היא", "תחלתן", "אע\"פ", "שאין", "סופן", "ורבי", "חנינא", "אמר", "תחלתן", "וסופן", "בעינן", "הכא", "תחלתן", "איכא", "סופן", "ליכא"]

def words : List String := paragraph1 ++ paragraph2
abbrev pureDays (beginning ending ravView : Bool) : Bool := beginning && (ending || ravView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["לרבי", "אליעזר", "מהו"]) else
  if p = «rav» then decide ((words.drop 19).take 4 = ["אמר", "רב", "היא", "היא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 27).take 4 = ["ורבי", "חנינא", "אמר", "תחלתן"]) else
  false

theorem textualCase (e r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 3).take 3 = ["תחלתן", "וסופן", "בעינן"]) ∧
    (pureDays true true r = true ∧ pureDays false e r = false ∧ pureDays true false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (b e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 21).take 3 = ["היא", "היא", "תחלתן"]) ∧
    (pureDays true false true = true ∧ (pureDays b e true = b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.BeginningWithoutTheEnd
