import VerifiedTalmud.Catalog
/-! 16a:9–11. Use Rav Pappa’s inclusive threshold and the strict one attributed to Rav Huna son of Rav Yehoshua. Measure both lengths in the same unit. Assume integer lengths. An odd total rules out equality. -/
namespace Talmud.EqualPartitionBoundary
open Catalog

def paragraph9 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "אם", "היה", "פרוץ", "מרובה", "על", "העומד", "אף", "כנגד", "העומד", "אסור", "הא", "כעומד", "מותר", "שמע", "מינה"]
def paragraph10 : List String := ["לימא", "תיהוי", "תיובתיה", "דר\"ה", "בריה", "דרב", "יהושע", "אמר", "לך", "וליטעמיך", "אימא", "סיפא", "אם", "היה", "עומד", "מרובה", "על", "הפרוץ", "אף", "כנגד", "הפרוץ", "מותר", "הא", "כפרוץ", "אסור"]
def paragraph11 : List String := ["סיפא", "קשיא", "לרב", "פפא", "רישא", "קשיא", "לר\"ה", "בריה", "דרב", "יהושע"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
def permits (p : Person) (solid gap : Nat) := if p = «rav-pappa» then gap ≤ solid else gap < solid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 22).take 1 = ["דר\"ה"]) else
  if p = «rav-pappa» then decide ((words.drop 47).take 1 = ["פפא"]) else
  false

theorem textualCase (s g : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 3 = ["הא", "כעומד", "מותר"] ∧
     (words.drop 41).take 3 = ["הא", "כפרוץ", "אסור"]) ∧
    ((permits «rav-pappa» s g ∧ ¬ permits «rav-huna-b-r-yehoshua» s g) ↔ s = g) := by
  refine ⟨by decide, ?_⟩
  change (g ≤ s ∧ ¬ g < s) ↔ _
  omega

theorem consequence (s g : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 44).take 10 = ["סיפא", "קשיא", "לרב", "פפא", "רישא", "קשיא", "לר\"ה", "בריה", "דרב", "יהושע"]) ∧
    ((s+g)%2 = 1 → (permits «rav-pappa» s g ↔ permits «rav-huna-b-r-yehoshua» s g)) := by
  refine ⟨by decide, ?_⟩
  change _ → (g ≤ s ↔ g < s)
  omega

end Talmud.EqualPartitionBoundary
