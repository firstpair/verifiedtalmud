import VerifiedTalmud.Catalog
/-! 4a:11–12. The first flag marks a slave who is wholly a slave, the second one who is half free. A full slave is exempt by the analogy to a woman, so the verse is needed only for one who is half slave and half free, as Ravina says. The flags mark a remaining slave part and a free part. The mishna’s phrase covers one who is not fully emancipated: a person with any slave part is exempt, and only a wholly free man is obligated. -/
namespace Talmud.HalfSlaveAtTheFestivalAppearance
open Catalog

def paragraph11 : List String := ["הא", "למה", "לי", "קרא", "מכדי", "כל", "מצוה", "שהאשה", "חייבת", "בה", "עבד", "חייב", "בה", "כל", "מצוה", "שאין", "האשה", "חייבת", "בה", "אין", "העבד", "חייב", "בה", "דגמר", "לה", "לה", "מאשה"]
def paragraph12 : List String := ["אמר", "רבינא", "לא", "נצרכה", "אלא", "למי", "שחציו", "עבד", "וחציו", "בן", "חורין", "דיקא", "נמי", "דקתני", "נשים", "ועבדים", "שאינן", "משוחררין", "מאי", "שאינן", "משוחררין", "אילימא", "שאינן", "משוחררין", "כלל", "ליתני", "עבדים", "סתמא", "אלא", "לאו", "שאינן", "משוחררין", "לגמרי", "ומאי", "נינהו", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "ש\"מ:"]

def words : List String := paragraph11 ++ paragraph12
abbrev needsVerse (fullSlave halfFree : Bool) := !fullSlave && halfFree
abbrev obligatedToAppear (slavePart freePart : Bool) := !slavePart && freePart

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 27).take 4 = ["אמר", "רבינא", "לא", "נצרכה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 4 = ["דגמר", "לה", "לה", "מאשה"]) ∧
    (needsVerse true h = false ∧ needsVerse false true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 62).take 6 = ["מי", "שחציו", "עבד", "וחציו", "בן", "חורין"]) ∧
    (obligatedToAppear true f = false ∧ obligatedToAppear false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HalfSlaveAtTheFestivalAppearance
