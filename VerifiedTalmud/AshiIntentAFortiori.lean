import VerifiedTalmud.Catalog
/-! 10a:10. The first flag says that intent disqualifies in the case where a stated act is valid. The second says the same of the case where the stated act is itself invalid. An a fortiori inference only transfers a stringency that the lenient case has. -/
namespace Talmud.AshiIntentAFortiori
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אשי", "הכי", "קאמר", "ומה", "במקום", "שאם", "אמר", "הריני", "שוחט", "לשם", "פלוני", "שהוא", "כשר", "לזרוק", "דמו", "(שלא", "לשמו)", "לשם", "פלוני", "פסול", "מקום", "שאם", "אמר", "הריני", "שוחט", "שלא", "לשמן", "שהוא", "פסול", "[שחטו", "ע\"מ]", "לזרוק", "דמן", "שלא", "לשמן", "אינו", "דין", "שיהא", "פסול"]

abbrev holds (lenient strict : Bool) := !lenient || strict

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 38).take 4 = ["אינו", "דין", "שיהא", "פסול"]) ∧
    (holds true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 6 = ["אלא", "אמר", "רב", "אשי", "הכי", "קאמר"]) ∧
    (holds false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AshiIntentAFortiori
