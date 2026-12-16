import VerifiedTalmud.Catalog
/-! 21b:4–5. The Rabbis distinguish a hypothetical prefixed form from the bare noun. The latter supplies the requirement of an account. Under the Rabbis’ reading the account must be written. The proposed analogy to betrothal cannot substitute money for writing. Other divorce requirements are outside this test. -/
namespace Talmud.TheAccountAndTheActOfWriting
open Catalog

def paragraph4 : List String := ["ורבנן", "אי", "כתיב", "בספר", "כדקאמרת", "השתא", "דכתיב", "ספר", "לספירת", "דברים", "הוא", "דאתא"]
def paragraph5 : List String := ["ורבנן", "האי", "וכתב", "מאי", "עבדי", "ליה", "מיבעי", "להו", "בכתיבה", "מתגרשת", "ואינה", "מתגרשת", "בכסף", "ס\"ד", "אמינא", "אקיש", "יציאה", "להויה", "מה", "הוייה", "בכסף", "אף", "יציאה", "נמי", "בכסף", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev document145 (account written _money : Bool) := account && written

theorem textualCase  :
    ((words.drop 1).take 4 = ["אי", "כתיב", "בספר", "כדקאמרת"] ∧
     (words.drop 5).take 7 = ["השתא", "דכתיב", "ספר", "לספירת", "דברים", "הוא", "דאתא"]) ∧
    (paragraph4[3]? = some "בספר" ∧ paragraph4[7]? = some "ספר" ∧ paragraph4.drop 8 = ["לספירת","דברים","הוא","דאתא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a w : Bool) :
    ((words.drop 20).take 5 = ["בכתיבה", "מתגרשת", "ואינה", "מתגרשת", "בכסף"] ∧
     (words.drop 30).take 8 = ["מה", "הוייה", "בכסף", "אף", "יציאה", "נמי", "בכסף", "קמ\"ל"]) ∧
    (document145 a w true = document145 a w false ∧ (document145 a w true = true ↔ a = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

end Talmud.TheAccountAndTheActOfWriting
