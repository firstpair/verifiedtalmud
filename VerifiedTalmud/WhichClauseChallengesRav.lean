import VerifiedTalmud.Catalog
/-! 119a:1–3. Track only the two initial objections. The bone is either a handle or protection for food. The reply allows either interpretation to be developed. This paragraph does not yet supply the resolutions. -/
namespace Talmud.WhichClauseChallengesRav
open Catalog

def paragraph1 : List String := ["ורב", "האי", "במאי", "אוקים", "לה", "אי", "ביד", "קשיא", "רישא"]
def paragraph2 : List String := ["אי", "בשומר", "קשיא", "סיפא"]
def paragraph3 : List String := ["איבעית", "אימא", "בשומר", "איבעית", "אימא", "ביד"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Role where | handle | protection deriving DecidableEq
inductive Clause where | first | last deriving DecidableEq
abbrev difficult (r : Role) := match r with | .handle => Clause.first | .protection => Clause.last

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase (x y : Role) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["אי", "ביד", "קשיא", "רישא"] ∧
     (words.drop 9).take 4 = ["אי", "בשומר", "קשיא", "סיפא"]) ∧
    (difficult x = difficult y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem consequence (r : Role) :
    (inPassage «rav» = true ∧
     (words.drop 13).take 6 = ["איבעית", "אימא", "בשומר", "איבעית", "אימא", "ביד"]) ∧
    (¬ (difficult r ≠ .first ∧ difficult r ≠ .last)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhichClauseChallengesRav
