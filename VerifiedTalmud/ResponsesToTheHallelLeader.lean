import VerifiedTalmud.Catalog
/-! 38a:8–10. The first group requires repetition of the words, while an adult leader in the second case receives the refrain. For the lines governed by custom, doubling adds a full second rendition. Rava’s discussion of what can be learned from practice begins here and continues on 38b. -/
namespace Talmud.ResponsesToTheHallelLeader
open Catalog

def paragraph8 : List String := ["מתני׳", "מי", "שהיה", "עבד", "או", "אשה", "או", "קטן", "מקרין", "אותו", "עונה", "אחריהן", "מה", "שהן", "אומרין", "ותבא", "לו", "מאירה", "אם", "היה", "גדול", "מקרא", "אותו", "עונה", "אחריו", "הללויה", "מקום", "שנהגו", "לכפול", "יכפול", "לפשוט", "יפשוט", "לברך", "יברך", "הכל", "כמנהג", "המדינה:"]
def paragraph9 : List String := ["גמ׳", "ת\"ר", "באמת", "אמרו", "בן", "מברך", "לאביו", "ועבד", "מברך", "לרבו", "ואשה", "מברכת", "לבעלה", "אבל", "אמרו", "חכמים", "תבא", "מאירה", "לאדם", "שאשתו", "ובניו", "מברכין", "לו"]
def paragraph10 : List String := ["אמר", "רבא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev response265 (qualified : Bool) (line : String) := if qualified then "Halleluya" else line
abbrev repeats265 (localDouble : Bool) (lines : Nat) := if localDouble then 2 * lines else lines

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 61).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["עונה", "אחריהן", "מה", "שהן", "אומרין"] ∧
     (words.drop 18).take 8 = ["אם", "היה", "גדול", "מקרא", "אותו", "עונה", "אחריו", "הללויה"]) ∧
    (∀ line, response265 false line = line ∧ response265 true line = "Halleluya") := by
  refine ⟨by decide, ?_⟩
  intro line; exact ⟨rfl,rfl⟩

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 26).take 6 = ["מקום", "שנהגו", "לכפול", "יכפול", "לפשוט", "יפשוט"] ∧
     (words.drop 34).take 3 = ["הכל", "כמנהג", "המדינה:"] ∧
     (words.drop 60).take 2 = ["אמר", "רבא"]) ∧
    (repeats265 true n = repeats265 false n + n) := by
  refine ⟨by decide, ?_⟩
  simp [repeats265] <;> omega

end Talmud.ResponsesToTheHallelLeader
