import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47b:6–7. The flags mark an appearance like the liver and like flesh. The mnemonic is “flesh in the field, tereifa”. The speaker, Rav Kahana, is not named because several sages bear the name. The first flag marks a yellowish colour like dodder, saffron or egg yolk, the second a green like leeks, which is kosher. -/
namespace Talmud.LungsLikeLiverOrDodder
open Catalog

def paragraph6 : List String := ["אמר", "רב", "כהנא", "ככבדא", "כשרה", "כבשרא", "טרפה", "וסימניך", "(שמות", "כב,", "ל)", "ובשר", "בשדה", "טרפה"]
def paragraph7 : List String := ["אמר", "רב", "סמא", "בריה", "דרבא", "האי", "ריאה", "דדמיא", "ככשותא", "וכמוריקא", "וכגון", "ביעתא", "טרפה", "אלא", "ירוקה", "דכשרה", "היכי", "דמיא", "ככרתי"]

def words : List String := paragraph6 ++ paragraph7
abbrev kosherLung (likeLiver likeFlesh : Bool) := likeLiver && !likeFlesh
abbrev tereifaColor (yellowish greenLikeLeek : Bool) := yellowish && !greenLikeLeek

def inPassage (p : Person) : Bool :=
  if p = «rav-sama-b-rava» then decide ((words.drop 15).take 4 = ["רב", "סמא", "בריה", "דרבא"]) else
  false

theorem textualCase (v f : Bool) :
    (inPassage «rav-sama-b-rava» = true ∧
     (words.drop 3).take 4 = ["ככבדא", "כשרה", "כבשרא", "טרפה"]) ∧
    (kosherLung v f = true ↔ (v = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases f <;> decide

theorem consequence (y g : Bool) :
    (inPassage «rav-sama-b-rava» = true ∧
     (words.drop 19).take 8 = ["האי", "ריאה", "דדמיא", "ככשותא", "וכמוריקא", "וכגון", "ביעתא", "טרפה"]) ∧
    (tereifaColor y g = true ↔ (y = true ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases g <;> decide

end Talmud.LungsLikeLiverOrDodder
