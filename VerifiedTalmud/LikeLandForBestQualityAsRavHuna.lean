import VerifiedTalmud.Catalog
/-! 9a:18–19. For payment from the best property: they count like land of the best quality. The first flag is that they count like land; the second that payment would be from the worst. It is the same as Rav Huna’s ruling; read “and so said Rav Asi”. Rav Asi is not identified with a catalog entry. The first flag is that Rav Huna said it; the second that Rav Asi said it. -/
namespace Talmud.LikeLandForBestQualityAsRavHuna
open Catalog

def paragraph18 : List String := ["אלא", "מאי", "הרי", "הן", "כקרקע", "לענין", "מיטב"]
def paragraph19 : List String := ["אי", "הכי", "היינו", "דרב", "הונא", "אימא", "וכן", "אמר", "רב", "אסי"]

def words : List String := paragraph18 ++ paragraph19
abbrev bestQuality (likeLand : Bool) (fromWorst : Bool) : Bool := likeLand && !fromWorst
abbrev sameRuling (hunaSaid asiSaid : Bool) : Bool := hunaSaid && asiSaid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 10).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 7 = ["אלא", "מאי", "הרי", "הן", "כקרקע", "לענין", "מיטב"]) ∧
    (bestQuality true false = true ∧ bestQuality l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 7).take 10 = ["אי", "הכי", "היינו", "דרב", "הונא", "אימא", "וכן", "אמר", "רב", "אסי"]) ∧
    (sameRuling true true = true ∧ sameRuling h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LikeLandForBestQualityAsRavHuna
