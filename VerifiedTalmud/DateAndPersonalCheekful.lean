import VerifiedTalmud.Catalog
/-! 80b:1–2. Assume his cheekful exceeds a quarter-log. Compare liability exactly at the smaller measure. Use Abaye’s explanation of relief to assign a common date volume and individual cheekfuls. -/
namespace Talmud.DateAndPersonalCheekful
open Catalog

def paragraph1 : List String := ["כי", "אתשיל", "בעוג", "מלך", "הבשן", "אתשיל", "דהוו", "ליה", "בית", "שמאי", "לחומרא"]
def paragraph2 : List String := ["מתקיף", "לה", "ר'", "זירא", "מ\"ש", "אכילה", "דכל", "חד", "וחד", "בככותבת", "ומ\"ש", "שתיה", "דכל", "חד", "וחד", "בדידיה", "א\"ל", "אביי", "קים", "להו", "לרבנן", "בככותבת", "דבהכי", "מיתבא", "דעתיה", "בציר", "מהכי", "לא", "מיתבא", "בשתיה", "בדידיה", "מיתבא", "דעתיה", "בדחבריה", "לא", "מיתבא", "דעתיה"]

def words : List String := paragraph1 ++ paragraph2
abbrev measure (drink : Bool) (date cheek : Nat) := if drink then cheek else date

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 13).take 2 = ["ר'", "זירא"]) else
  if p = «abaye» then decide ((words.drop 28).take 1 = ["אביי"]) else
  false

theorem textualCase (q c d : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 9 = ["בעוג", "מלך", "הבשן", "אתשיל", "דהוו", "ליה", "בית", "שמאי", "לחומרא"]) ∧
    (q < c → q < measure true d c) := by
  refine ⟨by decide, ?_⟩
  simp [measure]

theorem consequence (d a b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 6 = ["מ\"ש", "אכילה", "דכל", "חד", "וחד", "בככותבת"] ∧
     (words.drop 40).take 4 = ["בשתיה", "בדידיה", "מיתבא", "דעתיה"]) ∧
    (measure false d a = measure false d b ∧ (measure true d a = measure true d b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  simp [measure]

end Talmud.DateAndPersonalCheekful
