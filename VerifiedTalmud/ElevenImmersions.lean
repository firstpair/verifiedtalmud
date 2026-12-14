import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 69a:17–18. The mishna gives seven for a menstruant and two for a zava after a sighting on one day. Twilight belongs to two days, so each count rises by one, as Rav Yirmeya of Difti explains. Eight are for the doubt of menstruation and three for the doubt of ziva. -/
namespace Talmud.ElevenImmersions
open Catalog

def paragraph17 : List String := ["י\"א", "מאי", "עבידתייהו", "אמר", "רב", "ירמיה", "מדפתי", "כגון", "שבאת", "לפנינו", "בין", "השמשות"]
def paragraph18 : List String := ["והויין", "תמני", "לנדה", "ותלת", "לזיבה"]

def words : List String := paragraph17 ++ paragraph18


def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 5).take 2 = ["ירמיה", "מדפתי"]) else
  false

theorem textualCase (n z : Nat) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 7).take 5 = ["כגון", "שבאת", "לפנינו", "בין", "השמשות"]) ∧
    (n = 7 → z = 2 → (n + 1) + (z + 1) = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n z : Nat) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 12).take 5 = ["והויין", "תמני", "לנדה", "ותלת", "לזיבה"]) ∧
    (n = 8 → z = 3 → n + z = 11) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElevenImmersions
