import VerifiedTalmud.Catalog
/-! 3:7:5. The first flag marks the time before the agricultural workers stop, the second heaping in the manner of manure spreaders. After the workers stop no one would suspect him, so the doubt does not arise. Before the workers stop, heaping in the way of manure spreaders looks like field work; that is why Rebbi Abun asks whether it is permitted, and the model records only that the question arises. -/
namespace Talmud.AbunHeapsBeforeWorkStops
open Catalog

def words : List String := ["רִבִּי", "אָבוּן", "בָּעֵי", "עַד", "שֶׁלֹֹּא", "פָּסְקוּ", "עוֹבְדֵי", "עֲבוֹדָה", "מַהוּ", "לִצְבּוֹר", "עָפָר", "בְּתוֹךְ", "שָׂדֵהוּ", "כְדֶרֶךְ", "הַמְּזַבְּלִים."]

abbrev looksLikeWork (beforeStop asManure : Bool) : Bool := beforeStop && asManure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 0).take 3 = ["רִבִּי", "אָבוּן", "בָּעֵי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 3).take 5 = ["עַד", "שֶׁלֹֹּא", "פָּסְקוּ", "עוֹבְדֵי", "עֲבוֹדָה"]) ∧
    (looksLikeWork false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 8).take 6 = ["מַהוּ", "לִצְבּוֹר", "עָפָר", "בְּתוֹךְ", "שָׂדֵהוּ", "כְדֶרֶךְ"]) ∧
    (looksLikeWork true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbunHeapsBeforeWorkStops
