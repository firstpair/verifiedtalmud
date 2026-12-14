import VerifiedTalmud.Catalog
/-! 17b:3–4. Severity is numbered 0 for permitted, 1 for deliberate and 2 for artifice. One who used artifice may not eat. Artifice is different: the Sages were stricter with it than with a deliberate transgression, so it proves nothing about deliberate baking. -/
namespace Talmud.ArtificeStricterThanIntent
open Catalog

def paragraph3 : List String := ["אבל", "מבשל", "הוא", "ליו\"ט", "ואם", "הותיר", "הותיר", "לשבת", "ובלבד", "שלא", "יערים", "ואם", "הערים", "אסור"]
def paragraph4 : List String := ["אמר", "רב", "אשי", "הערמה", "קא", "אמרת", "שאני", "הערמה", "דאחמירו", "בה", "רבנן", "טפי", "ממזיד"]

def words : List String := paragraph3 ++ paragraph4
abbrev severity (artifice deliberate : Bool) : Nat := if artifice then 2 else if deliberate then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 14).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 6 = ["ובלבד", "שלא", "יערים", "ואם", "הערים", "אסור"]) ∧
    (severity true false = 2 ∧ severity false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 20).take 7 = ["שאני", "הערמה", "דאחמירו", "בה", "רבנן", "טפי", "ממזיד"]) ∧
    (severity false true < severity true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArtificeStricterThanIntent
