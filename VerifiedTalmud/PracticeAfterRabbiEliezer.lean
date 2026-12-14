import VerifiedTalmud.Catalog
/-! 7b:6–7. 1 stands for Rabbi Eliezer’s view and 2 for Rabbi Yehoshua’s. The passage gives that fear as the reason for not following him in his lifetime. -/
namespace Talmud.PracticeAfterRabbiEliezer
open Catalog

def paragraph6 : List String := ["אין", "אומרים", "למי", "שלא", "ראה", "את", "החדש", "יבא", "ויעיד", "אלא", "למי", "שראהו", "כל", "ימיו", "של", "רבי", "אליעזר", "היו", "עושין", "כרבי", "יהושע", "לאחר", "פטירתו", "של", "רבי", "אליעזר", "החזיר", "רבי", "יהושע", "את", "הדבר", "ליושנו"]
def paragraph7 : List String := ["כרבי", "אליעזר", "בחייו", "מ\"ט", "לא", "משום", "דרבי", "אליעזר", "שמותי", "הוא", "וסבר", "אי", "עבדינן", "כוותיה", "בחדא", "עבדינן", "כוותיה", "באחרנייתא"]

def words : List String := paragraph6 ++ paragraph7
abbrev practice (eliezerAlive : Bool) : Nat := if eliezerAlive then 2 else 1
abbrev safeToFollow (eliezerAlive : Bool) := !eliezerAlive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 9 = ["כל", "ימיו", "של", "רבי", "אליעזר", "היו", "עושין", "כרבי", "יהושע"]) ∧
    (practice true = 2 ∧ practice false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 43).take 7 = ["אי", "עבדינן", "כוותיה", "בחדא", "עבדינן", "כוותיה", "באחרנייתא"]) ∧
    (safeToFollow a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PracticeAfterRabbiEliezer
