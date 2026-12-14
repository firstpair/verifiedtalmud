import VerifiedTalmud.Catalog
/-! 75a:3–5. Represent only the objection based on losing the option to marry relatives in a prominent family. Take the reply’s preference assumption as local to the proposed case. Reversing the roles while dropping that preference changes the outcome only for a prominent family. -/
namespace Talmud.RavaKinshipObjection
open Catalog

def paragraph3 : List String := ["רבא", "אמר", "הכא", "באשה", "חשובה", "עסקינן", "דאמר", "לא", "ניחא", "לי", "דאיתסר", "בקרובותיה"]
def paragraph4 : List String := ["אי", "הכי", "סיפא", "דקתני", "אבל", "הוא", "שהלך", "אצל", "חכם", "והתירו", "אצל", "רופא", "וריפא", "אותו", "מקודשת", "ליתני", "אינה", "מקודשת", "ולימא", "הכא", "באדם", "חשוב", "עסקינן", "דאמרה", "לא", "ניחא", "לי", "דאיתסר", "בקריביה"]
def paragraph5 : List String := ["איהי", "בכל", "דהו", "ניחא", "לה", "כדריש", "לקיש", "דאמר", "ר\"ל", "טב", "למיתב", "טן", "דו", "מלמיתב", "ארמלו", "אביי", "אמר", "דשומשמנא", "גברא", "כורסיה", "בי", "חראתא", "רמי", "לה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev objection (important wantsKin : Bool) := important && wantsKin

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 47).take 1 = ["לקיש"]) else
  if p = «abaye» then decide ((words.drop 56).take 1 = ["אביי"]) else
  false

theorem textualCase (i w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["רבא", "אמר", "הכא", "באשה", "חשובה", "עסקינן"] ∧
     (words.drop 6).take 6 = ["דאמר", "לא", "ניחא", "לי", "דאיתסר", "בקרובותיה"]) ∧
    (objection i w = true ↔ i = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 4 = ["הכא", "באדם", "חשוב", "עסקינן"] ∧
     (words.drop 41).take 7 = ["איהי", "בכל", "דהו", "ניחא", "לה", "כדריש", "לקיש"]) ∧
    (objection i true ≠ objection i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RavaKinshipObjection
