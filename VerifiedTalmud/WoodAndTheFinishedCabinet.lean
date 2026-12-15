import VerifiedTalmud.Catalog
/-! 98b:20–21. Explanatory means the later case specifies the earlier one. Compare with reading the two as distinct. Fix raw wood and test the proposed counterexample under an interpretation denying acquisition. This models the rejoinder without deciding ownership. -/
namespace Talmud.WoodAndTheFinishedCabinet
open Catalog

def paragraph20 : List String := ["והכי", "נמי", "מסתברא", "דכיצד", "קתני", "דאי", "סלקא", "דעתך", "רישא", "עצים", "השתא", "אשמעינן", "עצים", "חייבין", "לשלם", "ולא", "אמרינן", "אומן", "קונה", "בשבח", "כלים", "שידה", "תיבה", "ומגדל", "מבעיא"]
def paragraph21 : List String := ["אי", "משום", "הא", "לא", "איריא", "תנא", "סיפא", "לגלויי", "רישא", "שלא", "תאמר", "רישא", "שידה", "תיבה", "ומגדל", "אבל", "עצים", "לא", "תנא", "סיפא", "שידה", "תיבה", "ומגדל", "מכלל", "דרישא", "עצים", "ואפ\"ה", "חייב", "לשלם"]

def words : List String := paragraph20 ++ paragraph21
abbrev textCovers (raw explanatory : Bool) := !raw || !explanatory
abbrev informative (raw explanatory acquires : Bool) := textCovers raw explanatory && raw && !acquires

theorem textualCase (r : Bool) :
    ((words.drop 3).take 2 = ["דכיצד", "קתני"] ∧
     (words.drop 21).take 4 = ["שידה", "תיבה", "ומגדל", "מבעיא"]) ∧
    (textCovers r true ≠ textCovers r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    ((words.drop 30).take 4 = ["תנא", "סיפא", "לגלויי", "רישא"] ∧
     (words.drop 48).take 6 = ["מכלל", "דרישא", "עצים", "ואפ\"ה", "חייב", "לשלם"]) ∧
    (informative true e false = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WoodAndTheFinishedCabinet
