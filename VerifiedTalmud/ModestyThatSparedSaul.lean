import VerifiedTalmud.Catalog
/-! 62b:8–9. By Torah law a pursuer may be killed; the second flag records Saul’s modesty. A fence within a fence, a cave within a cave, and he covered himself like a sukka. -/
namespace Talmud.ModestyThatSparedSaul
open Catalog

def paragraph8 : List String := ["ואמר", "ואמרתי", "מיבעי", "ליה", "ותחס", "וחסתי", "מיבעי", "ליה", "אמר", "רבי", "אלעזר", "אמר", "לו", "דוד", "לשאול", "מן", "התורה", "בן", "הריגה", "אתה", "שהרי", "רודף", "אתה", "והתורה", "אמרה", "בא", "להרגך", "השכם", "להרגו", "אלא", "צניעות", "שהיתה", "בך", "היא", "חסה", "עליך"]
def paragraph9 : List String := ["ומאי", "היא", "דכתיב", "(שמואל", "א", "כד,", "ד)", "ויבא", "אל", "גדרות", "הצאן", "על", "הדרך", "ושם", "מערה", "ויבא", "שאול", "להסך", "את", "רגליו", "תנא", "גדר", "לפנים", "מן", "גדר", "ומערה", "לפנים", "ממערה", "להסך", "אמר", "ר'", "אלעזר", "מלמד", "שסכך", "עצמו", "כסוכה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev spared (pursuer modest : Bool) := !pursuer || modest
abbrev secluded (innerFence innerCave covered : Bool) := innerFence && innerCave && covered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 6 = ["אמר", "רבי", "אלעזר", "אמר", "לו", "דוד"]) else
  if p = «king-david» then decide ((words.drop 11).take 4 = ["אמר", "לו", "דוד", "לשאול"]) else
  if p = «king-saul» then decide ((words.drop 51).take 3 = ["ויבא", "שאול", "להסך"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 30).take 6 = ["צניעות", "שהיתה", "בך", "היא", "חסה", "עליך"]) ∧
    (spared true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f c s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «king-david» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 57).take 7 = ["גדר", "לפנים", "מן", "גדר", "ומערה", "לפנים", "ממערה"]) ∧
    (secluded f c s = true ↔ f = true ∧ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> cases s <;> decide

end Talmud.ModestyThatSparedSaul
