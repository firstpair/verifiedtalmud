import VerifiedTalmud.Catalog
/-! 38b:10–12. The first flag marks a large cauldron, defined after Rabbi Yannai by whether a swallow’s head can enter. The second marks the view that a detrimental flavor is forbidden. The reconciliation assigns the second teaching to the view that a detrimental flavor is permitted. -/
namespace Talmud.SmallCauldronTest
open Catalog

def paragraph10 : List String := ["ת\"ר", "הכוספן", "של", "עובדי", "כוכבים", "שהוחמו", "חמין", "ביורה", "גדולה", "אסור", "ביורה", "קטנה", "מותר", "ואיזו", "היא", "יורה", "קטנה", "א\"ר", "ינאי", "כל", "שאין", "צפור", "דרור", "יכול", "ליכנס", "בתוכה"]
def paragraph11 : List String := ["ודלמא", "אדמויי", "אדמוה", "ועיילוה", "אלא", "כל", "שאין", "ראש", "צפור", "דרור", "יכול", "ליכנס", "בתוכה"]
def paragraph12 : List String := ["והתניא", "אחת", "יורה", "גדולה", "ואחת", "יורה", "קטנה", "מותר", "לא", "קשיא", "הא", "כמ\"ד", "נותן", "טעם", "לפגם", "אסור", "הא", "כמ\"ד", "נותן", "טעם", "לפגם", "מותר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev forbidden (large spoiledFlavorForbidden : Bool) := large && spoiledFlavorForbidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 18).take 1 = ["ינאי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 7).take 6 = ["ביורה", "גדולה", "אסור", "ביורה", "קטנה", "מותר"] ∧
     (words.drop 31).take 8 = ["כל", "שאין", "ראש", "צפור", "דרור", "יכול", "ליכנס", "בתוכה"]) ∧
    (forbidden l true = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 40).take 7 = ["אחת", "יורה", "גדולה", "ואחת", "יורה", "קטנה", "מותר"] ∧
     (words.drop 57).take 4 = ["נותן", "טעם", "לפגם", "מותר"]) ∧
    (forbidden l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SmallCauldronTest
