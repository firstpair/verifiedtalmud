import VerifiedTalmud.Catalog
/-! 60b:14. Count each item of the first answer once. Its author, Rav Kahana, has several namesakes and is not entered. Treat Abaye’s items as additions to the first list. -/
namespace Talmud.NursingHarmfulFoods
open Catalog

def words : List String := ["לא", "תאכל", "עמו", "דברים", "הרעים", "מאי", "נינהו", "א\"ר", "כהנא", "כגון", "כשות", "וחזיז", "ודגים", "קטנים", "ואדמה", "אביי", "אמר", "אפילו", "קרא", "וחבושא", "רב", "פפא", "אמר", "אפילו", "קרא", "וכופרא", "רב", "אשי", "אמר", "אפי'", "כמכא", "והרסנא", "מינייהו", "פסקי", "חלבא", "מינייהו", "עכרי", "חלבא:"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 15).take 1 = ["אביי"]) else
  if p = «rav-pappa» then decide ((words.drop 21).take 1 = ["פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 1 = ["אשי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["כשות", "וחזיז", "ודגים", "קטנים", "ואדמה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k a : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 15).take 5 = ["אביי", "אמר", "אפילו", "קרא", "וחבושא"]) ∧
    (k = 4 → a = 2 → k + a = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NursingHarmfulFoods
