import VerifiedTalmud.Catalog
/-! 75a:6. The first flag marks that she is married, the second that her husband has a lowly trade. Rav Pappa’s maxim, like Rav Ashi’s about lentils, says the trade does not matter. The first flag marks a lowly husband, the second that she is married. Rav Ashi says marriage alone satisfies her, whatever the husband. -/
namespace Talmud.WoolComberAndLentilsForThePot
open Catalog

def words : List String := ["רב", "פפא", "אמר", "דנפסא", "גברא", "תיקרייה", "בסיפי", "בבא", "ותיתיב", "רב", "אשי", "אמר", "דקלסא", "גברא", "לא", "בעי", "טלפחי", "לקידרא", "תנא", "וכולן", "מזנות", "ותולות", "בבעליהן:"]

abbrev content (married lowlyHusband : Bool) := married || (married && lowlyHusband)
abbrev needsLentils (lowlyHusband married : Bool) := !married || (lowlyHusband && !married)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["רב", "פפא", "אמר", "דנפסא"]) else
  if p = «rav-ashi» then decide ((words.drop 9).take 4 = ["רב", "אשי", "אמר", "דקלסא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 3).take 6 = ["דנפסא", "גברא", "תיקרייה", "בסיפי", "בבא", "ותיתיב"]) ∧
    (content true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 6 = ["דקלסא", "גברא", "לא", "בעי", "טלפחי", "לקידרא"]) ∧
    (needsLentils l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.WoolComberAndLentilsForThePot
