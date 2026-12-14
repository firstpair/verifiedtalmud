import VerifiedTalmud.Catalog
/-! 5b:10–11. The flags mark blood of the bull and the goat placed mixed, as Rabbi Yoshiya reads, and more bull blood than goat blood. Only with both does the goat blood survive in a mixture. He follows Rabbi Yonatan: the High Priest takes from each by itself, so nothing is mixed and nothing is proved. -/
namespace Talmud.BullAndGoatBloodMixedOrSeparate
open Catalog

def paragraph10 : List String := ["ואביי", "האי", "סברא", "מנא", "ליה", "(ויקרא", "טז,", "יח)", "מולקח", "מדם", "הפר", "ומדם", "השעיר", "והלא", "דם", "הפר", "מרובה", "משל", "שעיר", "מיכן", "לעולין", "שאין", "מבטלין", "זה", "את", "זה", "דתניא", "ולקח", "מדם", "הפר", "ומדם", "השעיר", "שיהו", "מעורבין", "דברי", "רבי", "יאשיה"]
def paragraph11 : List String := ["ורבא", "התם", "מזה", "בפני", "עצמו", "ומזה", "בפני", "עצמו", "וסבר", "לה", "כרבי", "יונתן"]

def words : List String := paragraph10 ++ paragraph11
abbrev provesNoNullification (mixedTogether moreBullBlood : Bool) := mixedTogether && moreBullBlood

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["ואביי", "האי", "סברא"]) else
  if p = «rava» then decide ((words.drop 37).take 2 = ["ורבא", "התם"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 34).take 3 = ["דברי", "רבי", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 47).take 2 = ["כרבי", "יונתן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 19).take 7 = ["מיכן", "לעולין", "שאין", "מבטלין", "זה", "את", "זה"] ∧
     (words.drop 32).take 5 = ["שיהו", "מעורבין", "דברי", "רבי", "יאשיה"]) ∧
    (provesNoNullification m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (v : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 39).take 6 = ["מזה", "בפני", "עצמו", "ומזה", "בפני", "עצמו"]) ∧
    (provesNoNullification false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BullAndGoatBloodMixedOrSeparate
