import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41a:5–7. The first flag marks a yevama who is the sister of a woman forbidding her, the second a prohibition of Torah law. A Torah prohibition removes the bond entirely; a rabbinic one leaves it, so she performs ḥalitza. Reish Lakish reports Rabbi’s teaching. In the next case Shmuel rules in accordance with Rabbi Yehuda ben Beteira. The name is kept without a generational number. -/
namespace Talmud.SisterOfDivorceeAndOfHalutza
open Catalog

def paragraph5 : List String := ["גמ׳", "מאי", "וכן", "אימא", "אבל", "המגרש"]
def paragraph6 : List String := ["אמר", "ריש", "לקיש", "כאן", "שנה", "רבי", "אחות", "גרושה", "מדברי", "תורה", "אחות", "חלוצה", "מדברי", "סופרים:"]
def paragraph7 : List String := ["שומרת", "יבם", "שקידש", "וכו':", "אמר", "שמואל", "הלכה", "כדברי", "רבי", "יהודה", "בן", "בתירא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev needsHalitza (forbiddenSister torahLevel : Bool) := forbiddenSister && !torahLevel
abbrev reportedBy (p : Person) : Option Person := if p = «rabi» then some «rabbi-shimon-b-lakish» else none

abbrev followsRuling (p : Person) := if p = «shmuel-(amora)» then some «yehuda-ben-beteira-unspecified» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 5 = ["אמר", "ריש", "לקיש", "כאן", "שנה"]) else
  if p = «rabi» then decide ((words.drop 10).take 4 = ["שנה", "רבי", "אחות", "גרושה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «yehuda-ben-beteira-unspecified» then decide ((words.drop 28).take 4 = ["רבי", "יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 6 = ["אחות", "גרושה", "מדברי", "תורה", "אחות", "חלוצה"]) ∧
    (needsHalitza true true = false ∧ needsHalitza true false = true ∧ needsHalitza false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «yehuda-ben-beteira-unspecified» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 26).take 6 = ["הלכה", "כדברי", "רבי", "יהודה", "בן", "בתירא"]) ∧
    (followsRuling «shmuel-(amora)» = some «yehuda-ben-beteira-unspecified» ∧ reportedBy «rabi» = some «rabbi-shimon-b-lakish» ∧ needsHalitza true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SisterOfDivorceeAndOfHalutza
