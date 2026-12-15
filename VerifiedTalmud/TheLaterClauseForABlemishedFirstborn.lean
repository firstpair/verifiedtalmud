import VerifiedTalmud.Catalog
/-! 37b:1–2. Assume the ordinary firstborn is given to the priest. Yishmael obtains the extension from the later clause of the verse. Compare coverage of the two cases by the argument without deciding any other offering rule. -/
namespace Talmud.TheLaterClauseForABlemishedFirstborn
open Catalog

def paragraph1 : List String := ["לימד", "על", "בכור", "בעל", "מום", "שניתן", "לכהן", "שלא", "מצינו", "לו", "בכל", "התורה", "כולה"]
def paragraph2 : List String := ["ורבי", "ישמעאל", "נפקא", "ליה", "מלך", "יהיה", "דסיפא"]

def words : List String := paragraph1 ++ paragraph2
abbrev priestlyGift (extensionFound blemished : Bool) := !blemished || extensionFound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 13).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 7 = ["לימד", "על", "בכור", "בעל", "מום", "שניתן", "לכהן"] ∧
     (words.drop 13).take 7 = ["ורבי", "ישמעאל", "נפקא", "ליה", "מלך", "יהיה", "דסיפא"]) ∧
    (priestlyGift true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 6 = ["שלא", "מצינו", "לו", "בכל", "התורה", "כולה"] ∧
     (words.drop 17).take 3 = ["מלך", "יהיה", "דסיפא"]) ∧
    (priestlyGift true b ≠ priestlyGift false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheLaterClauseForABlemishedFirstborn
