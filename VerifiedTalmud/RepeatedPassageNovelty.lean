import VerifiedTalmud.Catalog
/-! 19a:1–2. Let the repetition carry the old content plus the new matter, which is at least one item. The flag marks someone absorbed in another act. -/
namespace Talmud.RepeatedPassageNovelty
open Catalog

def paragraph1 : List String := ["דבעי", "למיכתב", "בהמה", "וחיה", "לכדרבי", "כתיב", "נמי", "שרץ", "כדתנא", "דבי", "רבי", "ישמעאל", "כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]
def paragraph2 : List String := ["ורבי", "אליעזר", "האי", "בה", "מאי", "עביד", "ליה", "פרט", "למתעסק"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable (absorbed : Bool) := !absorbed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["לכדרבי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 11).take 1 = ["ישמעאל"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 1 = ["אליעזר"]) else
  false

theorem textualCase (r o n : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 11 = ["כל", "פרשה", "שנאמרה", "ונשנית", "לא", "נשנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]) ∧
    (r = o + n → 1 ≤ n → o < r) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 2 = ["פרט", "למתעסק"]) ∧
    (liable m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RepeatedPassageNovelty
