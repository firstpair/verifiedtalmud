import VerifiedTalmud.Catalog
/-! 93a:3. Count the three named together as one branch. Let t count branches of the palm, of which one was grasped. -/
namespace Talmud.OneClusterOfThree
open Catalog

def words : List String := ["אמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "מאי", "דכתיב", "(שיר", "השירים", "ז,", "ט)", "אמרתי", "אעלה", "בתמר", "אוחזה", "בסנסניו", "אמרתי", "אעלה", "בתמר", "אלו", "ישראל", "ועכשיו", "לא", "עלה", "בידי", "אלא", "סנסן", "אחד", "של", "חנניה", "מישאל", "ועזריה"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 7).take 1 = ["יונתן"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 32).take 3 = ["חנניה", "מישאל", "ועזריה"]) else
  false

theorem textualCase (k b : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 29).take 6 = ["סנסן", "אחד", "של", "חנניה", "מישאל", "ועזריה"]) ∧
    (k = 3 → b = 1 → k = 3*b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     (words.drop 19).take 5 = ["אמרתי", "אעלה", "בתמר", "אלו", "ישראל"]) ∧
    (1 < t → t - 1 ≥ 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneClusterOfThree
