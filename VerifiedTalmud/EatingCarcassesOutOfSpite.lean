import VerifiedTalmud.Catalog
/-! 27a:9–10. Abaye disqualifies him and Rava does not; the first flag marks spite, the second Abaye’s view, on which the result turns. Rava requires a wicked man of monetary wrongdoing; without it (first flag false) he is not disqualified, whatever else he did. -/
namespace Talmud.EatingCarcassesOutOfSpite
open Catalog

def paragraph9 : List String := ["להכעיס", "אביי", "אמר", "פסול", "רבא", "אמר", "כשר"]
def paragraph10 : List String := ["אביי", "אמר", "פסול", "דהוה", "ליה", "רשע", "ורחמנא", "אמר", "אל", "תשת", "רשע", "עד", "ורבא", "אמר", "כשר", "רשע", "דחמס", "בעינן"]

def words : List String := paragraph9 ++ paragraph10
abbrev disqualified (outOfSpite abayeView : Bool) := outOfSpite && abayeView
abbrev ravaDisqualifies (monetaryWicked otherWicked : Bool) := monetaryWicked

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אביי", "אמר", "פסול"]) else
  if p = «rava» then decide ((words.drop 4).take 3 = ["רבא", "אמר", "כשר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["להכעיס", "אביי", "אמר", "פסול", "רבא", "אמר", "כשר"]) ∧
    (disqualified true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 3 = ["רשע", "דחמס", "בעינן"]) ∧
    (ravaDisqualifies false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.EatingCarcassesOutOfSpite
