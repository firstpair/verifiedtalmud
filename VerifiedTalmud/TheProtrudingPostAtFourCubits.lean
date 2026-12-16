import VerifiedTalmud.Catalog
/-! 5a:15. Rami bar Ḥama reports Rav Huna. On 5b the projection itself serves as the post below the threshold. Width and cubit length share a unit. The threshold belongs to the alleyway case. One smaller measurement step still belongs to the post case. -/
namespace Talmud.TheProtrudingPostAtFourCubits
open Catalog

def words : List String := ["גופא", "אמר", "רמי", "בר", "חמא", "אמר", "רב", "הונא", "לחי", "הבולט", "מדפנו", "של", "מבוי"]

abbrev further286 (width unit : Nat) := 4 * unit ≤ width

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (w u : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 1).take 12 = ["אמר", "רמי", "בר", "חמא", "אמר", "רב", "הונא", "לחי", "הבולט", "מדפנו", "של", "מבוי"]) ∧
    (w < 4*u → ¬ further286 w u) := by
  refine ⟨by decide, ?_⟩
  unfold further286
  omega

theorem consequence (u : Nat) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 8).take 5 = ["לחי", "הבולט", "מדפנו", "של", "מבוי"]) ∧
    (0 < u → further286 (4*u) u ∧ ¬ further286 (4*u-1) u) := by
  refine ⟨by decide, ?_⟩
  unfold further286
  omega

end Talmud.TheProtrudingPostAtFourCubits
