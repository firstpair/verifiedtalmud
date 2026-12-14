import VerifiedTalmud.Catalog
/-! 75a:2. Count each refusal once: relations, standing unclothed before him, and speaking with him from behind a fence. The first flag marks that the act would save life; the second that it belongs to forbidden intimacy, which the Sages did not allow even then. -/
namespace Talmud.ThreeRefusalsToTheLovesick
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מעשה", "באדם", "אחד", "שנתן", "עיניו", "באשה", "אחת", "והעלה", "לבו", "טינא", "ובאו", "ושאלו", "לרופאים", "ואמרו", "אין", "לו", "תקנה", "עד", "שתבעל", "אמרו", "חכמים", "ימות", "ואל", "תבעל", "לו", "תעמוד", "לפניו", "ערומה", "ימות", "ואל", "תעמוד", "לפניו", "ערומה", "תספר", "עמו", "מאחורי", "הגדר", "ימות", "ולא", "תספר", "עמו", "מאחורי", "הגדר"]

abbrev permitted (savesLife forbiddenIntimacy : Bool) := savesLife && !forbiddenIntimacy

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "מעשה"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 4 = ["ימות", "ואל", "תבעל", "לו"] ∧
     (words.drop 33).take 5 = ["ימות", "ואל", "תעמוד", "לפניו", "ערומה"] ∧
     (words.drop 42).take 6 = ["ימות", "ולא", "תספר", "עמו", "מאחורי", "הגדר"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 5 = ["אין", "לו", "תקנה", "עד", "שתבעל"]) ∧
    (permitted s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThreeRefusalsToTheLovesick
