import VerifiedTalmud.Catalog
/-! 11a:16–17. Keep the editorial bracket on the suggested form. Compare the original word, the suggestion and the resumed reading. Read the singular object as Pharaoh and the burdens as Israel’s, preserving the exact Aramaic sequence. -/
namespace Talmud.TaskmastersAndTheSingularObject
open Catalog

def paragraph16 : List String := ["שרי", "מסים", "דבר", "שמשים", "(לבנים)"]
def paragraph17 : List String := ["למען", "ענותו", "בסבלותם", "[ענותם", "מיבעי", "ליה]", "למען", "ענותו", "לפרעה", "בסבלותם", "דישראל"]

def words : List String := paragraph16 ++ paragraph17
abbrev objectForms := [paragraph17[1]?,paragraph17[3]?,paragraph17[7]?]
abbrev explanation := paragraph17.drop 8

def inPassage (p : Person) : Bool :=
  if p = «pharaoh» then decide ((words.drop 13).take 1 = ["לפרעה"]) else
  false

theorem textualCase  :
    (inPassage «pharaoh» = true ∧
     (words.drop 5).take 3 = ["למען", "ענותו", "בסבלותם"] ∧
     (words.drop 8).take 3 = ["[ענותם", "מיבעי", "ליה]"]) ∧
    (objectForms = [some "ענותו",some "[ענותם",some "ענותו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «pharaoh» = true ∧
     (words.drop 11).take 5 = ["למען", "ענותו", "לפרעה", "בסבלותם", "דישראל"]) ∧
    (explanation = ["לפרעה","בסבלותם","דישראל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TaskmastersAndTheSingularObject
