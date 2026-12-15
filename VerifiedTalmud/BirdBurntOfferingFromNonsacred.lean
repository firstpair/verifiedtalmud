import VerifiedTalmud.Catalog
/-! 21b:1–2. Flags: from non-sacred funds, by day, with the right hand. Like the sin offering, the bird burnt offering requires all three. First flag: the offering is a burnt offering; second: the head is fully severed. As the head and body are burned separately, so the nipping must sever the head; cutting most of the two signs is not enough. -/
namespace Talmud.BirdBurntOfferingFromNonsacred
open Catalog

def paragraph1 : List String := ["אלא", "מן", "החולין", "וביום", "ובידו", "הימנית", "אף", "עולת", "העוף", "אינה", "באה", "אלא", "מן", "החולין", "וביום", "ובידו", "הימנית"]
def paragraph2 : List String := ["אי", "מה", "להלן", "ברוב", "שנים", "אף", "כאן", "ברוב", "שנים", "ת\"ל", "(ויקרא", "א,", "טו)", "ומלק", "והקטיר", "מה", "הקטרה", "הראש", "בעצמו", "והגוף", "בעצמו", "אף", "מליקה", "הראש", "בעצמו", "והגוף", "בעצמו"]

def words : List String := paragraph1 ++ paragraph2
abbrev validBird (nonsacred byDay rightHand : Bool) : Bool := nonsacred && byDay && rightHand
abbrev validNipping (burnt severedFully : Bool) : Bool := !burnt || severedFully

theorem textualCase (n d r : Bool) :
    ((words.drop 6).take 11 = ["אף", "עולת", "העוף", "אינה", "באה", "אלא", "מן", "החולין", "וביום", "ובידו", "הימנית"]) ∧
    (validBird true true true = true ∧ validBird false d r = false ∧ validBird n false r = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases d <;> cases r <;> decide

theorem consequence (s : Bool) :
    ((words.drop 32).take 6 = ["מה", "הקטרה", "הראש", "בעצמו", "והגוף", "בעצמו"]) ∧
    (validNipping true s = s ∧ validNipping false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BirdBurntOfferingFromNonsacred
