import VerifiedTalmud.Catalog
/-! 53b:6–7. The three are the ox, the person and the pit. Only the person is liable. Only the pit is exempt. -/
namespace Talmud.ThreePushedIntoThePit
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "שור", "ואדם", "שדחפו", "לבור", "לענין", "נזקין", "כולן", "חייבין", "לענין", "ארבעה", "דברים", "ודמי", "ולדות", "אדם", "חייב", "ושור", "ובור", "פטור"]
def paragraph7 : List String := ["לענין", "כופר", "ושלשים", "של", "עבד", "שור", "חייב", "אדם", "ובור", "פטורים", "לענין", "כלים", "ושור", "פסולי", "המוקדשין", "אדם", "ושור", "חייבין", "ובור", "פטור"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "שור", "ואדם"]) else
  false

theorem textualCase (l e : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 10 = ["לענין", "ארבעה", "דברים", "ודמי", "ולדות", "אדם", "חייב", "ושור", "ובור", "פטור"]) ∧
    (l + e = 3 → l = 1 → e = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l e : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 10 = ["לענין", "כלים", "ושור", "פסולי", "המוקדשין", "אדם", "ושור", "חייבין", "ובור", "פטור"]) ∧
    (l + e = 3 → e = 1 → l = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreePushedIntoThePit
