import VerifiedTalmud.Catalog
/-! 101b:4–5. It is taught: in the outlying areas and in a vernacular manner, that is, outside the Temple. The first flag is that he pronounces the Name as written; the second that he does so outside the Temple. Three kings and four commoners, seven in all; the first king the baraita expounds is Jeroboam son of Nebat. -/
namespace Talmud.ThreeKingsAndFourCommoners
open Catalog

def paragraph4 : List String := ["אבא", "שאול", "אומר", "אף", "ההוגה", "את", "השם", "באותיותיו", "וכו':", "תנא", "ובגבולין", "ובלשון", "עגה:"]
def paragraph5 : List String := ["שלשה", "מלכים", "וארבעה", "הדיוטות", "וכו':", "ת\"ר", "ירבעם", "שריבע", "עם", "ד\"א", "ירבעם", "שעשה", "מריבה", "בעם", "דבר", "אחר", "ירבעם", "שעשה", "מריבה", "בין", "ישראל", "לאביהם", "שבשמים", "בן", "נבט", "בן", "שניבט", "ולא", "ראה"]

def words : List String := paragraph4 ++ paragraph5
abbrev loses (pronounces outsideTemple : Bool) : Bool := pronounces && outsideTemple
abbrev kings : Nat := 3
abbrev commoners : Nat := 4

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 0).take 2 = ["אבא", "שאול"]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 19).take 1 = ["ירבעם"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «abba-shaul» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 9).take 3 = ["תנא", "ובגבולין", "ובלשון"]) ∧
    (loses true true = true ∧ loses false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n : Nat) :
    (inPassage «abba-shaul» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 13).take 4 = ["שלשה", "מלכים", "וארבעה", "הדיוטות"]) ∧
    (kings + commoners + n = 7 + n) := by
  refine ⟨by decide, ?_⟩
  unfold kings commoners
  omega

end Talmud.ThreeKingsAndFourCommoners
