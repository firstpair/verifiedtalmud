import VerifiedTalmud.Catalog
/-! 5a:18, 5a:28. Treat the authorized match of the two phrases and the source case’s fixed penalty as separate premises. The reading transfers stoning only when both are supplied. Ravina requires an independent weight under Rav Yehuda’s reading. If a first portion was measured with a surplus, using that portion as the next standard carries the whole surplus into the baseline before any further tipping. -/
namespace Talmud.TwoUsesOfMatchingTerms
open Catalog

def paragraph18 : List String := ["דתניא", "נאמר", "כאן", "דמיהם", "בם", "ונאמר", "באוב", "וידעוני", "דמיהם", "בם", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה:"]
def paragraph28 : List String := ["ומאי", "בד", "בבד", "אמר", "רבינא", "שלא", "יניח", "משקל", "במשקל", "וישקול"]
def context5ap17 : List String := ["אמר", "רב", "אשי", "אל", "תהי", "ג\"ש", "קלה", "בעיניך", "שהרי", "נסקלים", "הן", "הן", "גופי", "תורה", "ולא", "לימדה", "הכתוב", "אלא", "מג\"ש"]
def context5ap27 : List String := ["אלא", "אמר", "רב", "יהודה", "דקנמן", "בשם", "אמאי", "מייתי", "מחציתו", "דחמש", "מאות", "חמשים", "ומאתים", "בחד", "זימנא", "וחמשים", "ומאתים", "בחד", "זימנא", "כיון", "דכולהון", "ה'", "מאות", "הויין", "נייתי", "ה'", "מאות", "בבת", "אחת", "ש\"מ", "מדקמייתי", "לה", "לקנמן", "בשם", "בתרי", "זימני", "הכרע", "אית", "ביה", "והקב\"ה", "יודע", "בהכרעות"]
def words : List String := paragraph18 ++ paragraph28

def transfer (common fixed : Bool) := common && fixed
def secondWeight (useIngredient : Bool) (target surplus : Nat) :=
  if useIngredient then target + surplus else target

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context5ap17.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «ravina-(i)» then decide ((words.drop 19).take 2 = ["אמר", "רבינא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context5ap27.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  false

theorem analogy (c s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 1).take 9 = ["נאמר", "כאן", "דמיהם", "בם", "ונאמר", "באוב", "וידעוני", "דמיהם", "בם"] ∧
     (words.drop 10).take 6 = ["מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה:"]) ∧
    (transfer c s ≠ transfer false s ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem independentWeights (n e : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 10 = ["ומאי", "בד", "בבד", "אמר", "רבינא", "שלא", "יניח", "משקל", "במשקל", "וישקול"]) ∧
    (secondWeight true n e - secondWeight false n e = e ∧ (secondWeight true n e = secondWeight false n e ↔ e = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [secondWeight] <;> omega

end Talmud.TwoUsesOfMatchingTerms
