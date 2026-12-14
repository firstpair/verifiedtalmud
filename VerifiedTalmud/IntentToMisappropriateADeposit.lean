import VerifiedTalmud.Catalog
/-! 43b:12–13. The flags mark Beit Hillel’s view, intent voiced before witnesses, and actual taking. Rava rules as Beit Hillel: intent alone does not make him liable. Rabbi Yishmael is cited just before for not requiring the owner’s knowledge. If he tilted the barrel and took a quarter-log he pays only the quarter; if he lifted it, acquiring it, he pays for all of it. -/
namespace Talmud.IntentToMisappropriateADeposit
open Catalog

def paragraph12 : List String := ["ואי", "נמי", "דאהדרה", "לדוכתה", "ואיתברא", "לאפוקי", "מדרבי", "ישמעאל", "דאמר", "לא", "בעינן", "דעת", "בעלים", "קא", "משמע", "לן", "דבעינן", "דעת", "בעלים", "ורבא", "אמר", "הלכה", "כבית", "הלל:"]
def paragraph13 : List String := ["מתני׳", "החושב", "לשלוח", "יד", "בפקדון", "בית", "שמאי", "אומרים", "חייב", "ובית", "הלל", "אומרים", "אינו", "חייב", "עד", "שישלח", "בו", "יד", "שנאמר", "(שמות", "כב,", "ז)", "אם", "לא", "שלח", "ידו", "במלאכת", "רעהו", "הטה", "את", "החבית", "ונטל", "הימנה", "רביעית", "ונשברה", "אינו", "משלם", "אלא", "רביעית", "הגביהה", "ונטל", "הימנה", "רביעית", "ונשברה", "משלם", "דמי", "כולה"]

def words : List String := paragraph12 ++ paragraph13
abbrev liable (hillelsView voicedIntent tookIt : Bool) : Bool := if hillelsView then tookIt else voicedIntent || tookIt
abbrev pays (lifted : Bool) (whole quarter : Nat) : Nat := if lifted then whole else quarter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 19).take 3 = ["ורבא", "אמר", "הלכה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["מדרבי", "ישמעאל"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 4 = ["ורבא", "אמר", "הלכה", "כבית"]) ∧
    (liable true i false = false ∧ liable false true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w q : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 52).take 11 = ["הטה", "את", "החבית", "ונטל", "הימנה", "רביעית", "ונשברה", "אינו", "משלם", "אלא", "רביעית"]) ∧
    (pays false w q = q ∧ pays true w q = w) := by
  refine ⟨by decide, ?_⟩
  simp [pays]

end Talmud.IntentToMisappropriateADeposit
