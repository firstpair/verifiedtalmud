import VerifiedTalmud.Catalog
/-! 62a:1–2. The first flag marks that the amulet is worn, the second that he holds it in his hand and carries it four cubits in the public domain. Rabbi Oshaya permits it only as long as he does not carry it in his hand four cubits. The first flag marks an amulet covered with leather, the second written text. The Gemara sets the case in a leather-covered amulet, whose writing is not exposed. -/
namespace Talmud.AmuletHeldInTheHand
open Catalog

def paragraph1 : List String := ["והתניא", "רבי", "אושעיא", "אומר", "ובלבד", "שלא", "יאחזנו", "בידו", "ויעבירנו", "ארבע", "אמות", "ברשות", "הרבים"]
def paragraph2 : List String := ["[אלא]", "הכא", "במאי", "עסקינן", "במחופה", "עור"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted (worn heldFourCubits : Bool) : Bool := worn && !heldFourCubits
abbrev intoBathroom (covered writing : Bool) : Bool := covered || !writing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 3 = ["רבי", "אושעיא", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 4).take 7 = ["ובלבד", "שלא", "יאחזנו", "בידו", "ויעבירנו", "ארבע", "אמות"]) ∧
    (permitted true true = false ∧ permitted true false = true ∧ permitted false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 14).take 5 = ["הכא", "במאי", "עסקינן", "במחופה", "עור"]) ∧
    (intoBathroom true w = true ∧ intoBathroom false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AmuletHeldInTheHand
