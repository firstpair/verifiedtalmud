import VerifiedTalmud.Catalog
/-! 2:1:5. A veil. A phorema. -/
namespace Talmud.HinumaVeil
open Catalog

def words : List String := ["בְּהִינוּמָה.", "תַּמָּן.", "נַמְנוּמָה.", "רַבָּנִין", "דְּהָכָא", "אָמְרִין.", "פֹּירֵיוֹמָא."]

abbrev glosses3139 : List String := ["veil","phorema"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["בְּהִינוּמָה.", "תַּמָּן.", "נַמְנוּמָה."]) ∧
    (glosses3139.head? = some "veil") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["רַבָּנִין", "דְּהָכָא", "אָמְרִין.", "פֹּירֵיוֹמָא."]) ∧
    (glosses3139.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HinumaVeil
