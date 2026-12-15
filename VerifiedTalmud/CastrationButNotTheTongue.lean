import VerifiedTalmud.Catalog
/-! 25a:6–7. Injuries: 0 one of the exposed limbs listed by the baraita, 1 castration of the testicles, 2 the tongue. Rabbi (Yehuda HaNasi) adds castration. Rabbi does not count the tongue, unlike ben Azzai. -/
namespace Talmud.CastrationButNotTheTongue
open Catalog

def paragraph6 : List String := ["אמר", "מר", "רבי", "אומר", "אף", "הסירוס", "סירוס", "דמאי", "אילימא", "סירוס", "דגיד", "היינו", "גוייה", "אלא", "לאו", "סירוס", "דביצים"]
def paragraph7 : List String := ["רבי", "אומר", "אף", "הסירוס", "ורבי", "לשון", "לא", "ורמינהו", "הרי", "מי", "שהיה", "מזה", "ונתזה", "הזאה", "על", "פיו", "רבי", "אומר", "היזה", "וחכמים", "אומרים", "לא", "היזה"]

def words : List String := paragraph6 ++ paragraph7
abbrev freed (injury : Nat) (rabbiView : Bool) : Bool := injury == 0 || (injury == 1 && rabbiView)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 4 = ["רבי", "אומר", "אף", "הסירוס"]) ∧
    (freed 1 true = true ∧ freed 1 false = false ∧ freed 0 r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 21).take 3 = ["ורבי", "לשון", "לא"]) ∧
    (freed 2 r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CastrationButNotTheTongue
