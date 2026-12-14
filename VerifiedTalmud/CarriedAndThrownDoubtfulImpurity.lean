import VerifiedTalmud.Catalog
/-! 64a:3–5. The first flag marks an item that was thrown, the second one of the listed exceptions. Items carried or dragged are as if placed, so a doubt about them is impure; thrown items are pure. The flags mark a thrown item and an exception: an olive-bulk of a corpse, an overshadowing, and whatever defiles from above as from below. Rami bar Ḥama then asks about a corpse in a vessel floating on water, which is left unresolved. -/
namespace Talmud.CarriedAndThrownDoubtfulImpurity
open Catalog

def paragraph3 : List String := ["ת\"ר", "כל", "הניטלין", "והנגררין", "ספיקן", "טמא", "מפני", "שהן", "כמונחין", "והנזרקין", "ספיקן", "טהור"]
def paragraph4 : List String := ["חוץ", "מן", "כזית", "המת", "והמאהיל", "על", "פני", "טומאה", "וכל", "דבר", "שמטמא", "מלמעלה", "כלמטה", "לאיתויי", "זב", "וזבה"]
def paragraph5 : List String := ["בעי", "רמי", "בר", "חמא", "מת", "בכלי", "וכלי", "צף", "על", "פני", "המים", "מהו", "בתר", "כלי", "אזלינן", "או", "בתר", "מיתא", "אזלינן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev doubtImpure (thrown exception : Bool) := !thrown || exception

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 28).take 4 = ["בעי", "רמי", "בר", "חמא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 9).take 3 = ["והנזרקין", "ספיקן", "טהור"]) ∧
    (doubtImpure false e = true ∧ doubtImpure true false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 12).take 4 = ["חוץ", "מן", "כזית", "המת"]) ∧
    (doubtImpure t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CarriedAndThrownDoubtfulImpurity
