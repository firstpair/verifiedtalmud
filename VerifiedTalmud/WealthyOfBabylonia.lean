import VerifiedTalmud.Catalog
/-! 32b:3–4. Count the request for a business venture and the need for food, neither of which was granted. A true flag marks one who shows mercy to others. -/
namespace Talmud.WealthyOfBabylonia
open Catalog

def paragraph3 : List String := ["ואמר", "רב", "נתן", "בר", "אבא", "אמר", "רב", "עתירי", "בבל", "יורדי", "גיהנם", "הם", "כי", "הא", "דשבתאי", "בר", "מרינוס", "אקלע", "לבבל", "בעא", "מנייהו", "עסקא", "ולא", "יהבו", "ליה", "מזוני", "מיזן", "נמי", "לא", "זינוהו"]
def paragraph4 : List String := ["אמר", "הני", "מערב", "רב", "קא", "אתו", "דכתיב", "(דברים", "יג,", "יח)", "ונתן", "לך", "רחמים", "ורחמך", "כל", "המרחם", "על", "הבריות", "בידוע", "שהוא", "מזרעו", "של", "אברהם", "אבינו", "וכל", "מי", "שאינו", "מרחם", "על", "הבריות", "בידוע", "שאינו", "מזרעו", "של", "אברהם", "אבינו"]

def words : List String := paragraph3 ++ paragraph4
abbrev fromAbraham (merciful : Bool) := merciful

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 3 = ["אמר", "רב", "עתירי"]) else
  if p = «abraham» then decide ((words.drop 52).take 1 = ["אברהם"]) else
  false

theorem textualCase (asked given : Nat) :
    (inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 19).take 6 = ["בעא", "מנייהו", "עסקא", "ולא", "יהבו", "ליה"] ∧
     (words.drop 26).take 4 = ["מיזן", "נמי", "לא", "זינוהו"]) ∧
    (asked = 2 → given = 0 → asked - given = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 44).take 10 = ["כל", "המרחם", "על", "הבריות", "בידוע", "שהוא", "מזרעו", "של", "אברהם", "אבינו"]) ∧
    (fromAbraham a = fromAbraham b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WealthyOfBabylonia
