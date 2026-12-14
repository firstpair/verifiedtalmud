import VerifiedTalmud.Catalog
/-! 22a:16–18. Encode salting, treatment with flour and treatment with gallnuts in that order. These are the reported combinations, without an assumption that other combinations are physically impossible. Hold salting fixed. Among the described hides the third treatment cannot distinguish a pair, whereas the flour treatment can. -/
namespace Talmud.ThreeHideStages
open Catalog

def paragraph16 : List String := ["מצה", "כמשמעו", "דלא", "מליח", "ודלא", "קמיח", "ודלא", "אפיץ", "למאי", "הלכתא", "להוצאת", "שבת", "וכמה", "שיעורו", "כדקתני", "רב", "שמואל", "בר", "יהודה", "כדי", "לצור", "משקל", "קטנה", "וכמה", "אמר", "אביי", "כי", "ריבעא", "דריבעא", "דפומבדיתא"]
def paragraph17 : List String := ["חיפה", "דמליח", "ולא", "קמיח", "ולא", "אפיץ", "למאי", "הילכתא", "להוצאת", "שבת", "וכמה", "שיעורו", "כדתנן", "עור", "כדי", "לעשות", "קמיע"]
def paragraph18 : List String := ["דיפתרא", "דמליח", "וקמיח", "ולא", "אפיץ", "למאי", "הילכתא", "להוצאת", "שבת", "וכמה", "שיעורו", "כדי", "לכתוב", "עליו", "את", "הגט:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev described (salt flour tan : Bool) := (salt, flour, tan) ∈ [(false,false,false),(true,false,false),(true,true,false)]

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-yehudah» then decide ((words.drop 16).take 1 = ["שמואל"]) else
  if p = «abaye» then decide ((words.drop 25).take 1 = ["אביי"]) else
  false

theorem textualCase (s f t : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["דלא", "מליח", "ודלא", "קמיח", "ודלא", "אפיץ"] ∧
     (words.drop 31).take 5 = ["דמליח", "ולא", "קמיח", "ולא", "אפיץ"] ∧
     (words.drop 48).take 4 = ["דמליח", "וקמיח", "ולא", "אפיץ"]) ∧
    (described s f t ↔ t = false ∧ (f = true → s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> cases t <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «rav-shmuel-b-yehudah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["מצה", "כמשמעו"] ∧
     (words.drop 30).take 2 = ["חיפה", "דמליח"] ∧
     (words.drop 47).take 3 = ["דיפתרא", "דמליח", "וקמיח"]) ∧
    (described true a b → described true c d → ((a,b) ≠ (c,d) ↔ a ≠ c)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.ThreeHideStages
