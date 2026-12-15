import VerifiedTalmud.Catalog
/-! 13b:22–24. The flags mark trousers tight against the body and priestly trousers. Rav Pappa infers that tight trousers are forbidden because they warm the body. The priests’ trousers were like riders’ breeches with no opening front or back, so they are not forbidden; Abaye speaks next. -/
namespace Talmud.PriestsTrousersHadNoOpening
open Catalog

def paragraph22 : List String := ["אמר", "רב", "פפא", "שמע", "מינה", "מכנסים", "אסורים", "והכתיב", "(שמות", "כח,", "מב)", "ועשה", "להם", "מכנסי", "בד", "לכסות", "בשר", "ערוה"]
def paragraph23 : List String := ["ההוא", "כדתניא", "מכנסי", "כהנים", "למה", "הן", "דומין", "כמין", "פמלניא", "של", "פרשים", "למעלה", "עד", "מתנים", "למטה", "עד", "ירכים", "ויש", "להם", "שנצים", "ואין", "להם", "לא", "בית", "הנקב", "ולא", "בית", "הערוה"]
def paragraph24 : List String := ["אמר", "אביי"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev trousersForbidden (tight priestly : Bool) : Bool := tight && !priestly
abbrev inferrer : Person := «rav-pappa»
abbrev nextSpeaker : Person := «abaye»

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 47).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 4 = ["שמע", "מינה", "מכנסים", "אסורים"]) ∧
    (inferrer = «rav-pappa» ∧ trousersForbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 38).take 8 = ["ואין", "להם", "לא", "בית", "הנקב", "ולא", "בית", "הערוה"]) ∧
    (nextSpeaker = «abaye» ∧ trousersForbidden t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PriestsTrousersHadNoOpening
