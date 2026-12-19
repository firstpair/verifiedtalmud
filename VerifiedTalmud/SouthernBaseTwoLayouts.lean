import VerifiedTalmud.Catalog
/-! 53a:14. In a one-dimensional model increase the coordinate northward. For Rabbi Asi’s first layout place the south edge at the central entrance and the remainder to its north. Place the northernmost point of the entrance south of the altar. The entire entrance then satisfies the same approach condition. -/
namespace Talmud.SouthernBaseTwoLayouts
open Catalog

def words : List String := ["אלא", "למאן", "דאמר", "יסוד", "דרומי", "מ\"ט", "א\"ר", "אסי", "קסבר", "האי", "תנא", "כוליה", "מזבח", "בצפון", "קאי", "ל\"א", "כוליה", "פתח", "בדרום", "קאי"]

def facesSouth (southEdge northEdge entrance : Nat) :=
  southEdge ≤ northEdge ∧ entrance ≤ southEdge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 7).take 2 = ["אסי", "קסבר"]) else
  false

theorem textualCase (center width : Nat) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 3).take 2 = ["יסוד", "דרומי"] ∧
     (words.drop 11).take 4 = ["כוליה", "מזבח", "בצפון", "קאי"]) ∧
    (facesSouth center (center + width) center) := by
  refine ⟨by decide, ?_⟩
  unfold facesSouth
  omega

theorem consequence (lo hi p limit : Nat) (a : lo ≤ hi) (h : p ≤ limit) (k : limit < lo) :
    (inPassage «rabbi-assi» = true ∧
     (words.drop 15).take 5 = ["ל\"א", "כוליה", "פתח", "בדרום", "קאי"]) ∧
    (facesSouth lo hi p) := by
  refine ⟨by decide, ?_⟩
  unfold facesSouth
  omega

end Talmud.SouthernBaseTwoLayouts
