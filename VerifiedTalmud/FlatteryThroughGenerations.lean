import VerifiedTalmud.Catalog
/-! 41b:14–15. The verse condemns those who call evil good and good evil. Rabbi Elazar is taken as Rabbi Elazar ben Pedat. Count the man flattered, his sons and his grandson. The proof is from Jeremiah’s answer to Hananiah ben Azzur. -/
namespace Talmud.FlatteryThroughGenerations
open Catalog

def paragraph14 : List String := ["ואמר", "רבי", "אלעזר", "כל", "אדם", "שיש", "בו", "חנופה", "נופל", "בגיהנם", "שנא'", "(ישעיהו", "ה,", "כ)", "הוי", "האומרים", "לרע", "טוב", "ולטוב", "רע", "וגו'", "מה", "כתיב", "אחריו", "לכן", "כאכל", "קש", "לשון", "אש", "וחשש", "להבה", "ירפה", "וגו'"]
def paragraph15 : List String := ["ואמר", "רבי", "אלעזר", "כל", "המחניף", "לחבירו", "סוף", "נופל", "בידו", "ואם", "אינו", "נופל", "בידו", "נופל", "ביד", "בניו", "ואם", "אינו", "נופל", "ביד", "בניו", "נופל", "ביד", "בן", "בנו", "שנא'", "(ירמיהו", "כח,", "ה)", "ויאמר", "ירמיה", "לחנניה", "אמן", "כן", "יעשה", "ה'", "יקם", "ה'", "את", "דבריך", "וכתי'"]

def words : List String := paragraph14 ++ paragraph15
abbrev flattery (deedIsEvil calledGood : Bool) := deedIsEvil == calledGood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «jeremiah» then decide ((words.drop 63).take 1 = ["ירמיה"]) else
  if p = «hanania-b-azzur» then decide ((words.drop 64).take 1 = ["לחנניה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «hanania-b-azzur» = true ∧
     (words.drop 3).take 7 = ["כל", "אדם", "שיש", "בו", "חנופה", "נופל", "בגיהנם"]) ∧
    (flattery true g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (h s g : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «jeremiah» = true ∧
     inPassage «hanania-b-azzur» = true ∧
     (words.drop 46).take 12 = ["נופל", "ביד", "בניו", "ואם", "אינו", "נופל", "ביד", "בניו", "נופל", "ביד", "בן", "בנו"]) ∧
    (h = 1 → s = 1 → g = 1 → h + s + g = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FlatteryThroughGenerations
