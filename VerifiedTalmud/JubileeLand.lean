import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JubileeLand
open Catalog

/- SOURCE: Arakhin 29a:17–19.
MODELING: Use Shimon’s Jubilee prerequisite for dedicated fields with the answer classifying foreign land as movables. Absence of this obstacle is not a complete validity ruling. -/

def blocked (p : Person) (land : Prop) (domestic : Prop) (jubilee : Prop) := p=«shimon-bar-yochai» ∧ land ∧ domestic ∧ ¬jubilee

def attribution17 : List String := ["ר\"ש", "בן", "יוחי", "אומר", "אין", "שדה", "חרמין", "נוהגין", "אלא", "בזמן", "שהיובל", "נוהג", "שנאמר", "(ויקרא", "כז,", "כא)", "והיה", "השדה", "בצאתו", "ביובל", "קודש", "לה'", "כשדה", "החרם", "ר\"ש", "בן", "אלעזר", "אומר", "אין", "גר", "תושב", "נוהג", "אלא", "בזמן", "שהיובל", "נוהג"]
def attribution18 : List String := ["אמר", "רב", "ביבי", "מ\"ט", "אתיא", "טוב", "טוב", "כתיב", "הכא", "(דברים", "טו,", "טז)", "כי", "טוב", "לו", "עמך", "וכתיב", "התם", "(דברים", "כג,", "יז)", "בטוב", "לו", "לא", "תוננו"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((attribution17.drop 24).take 3 = ["ר\"ש", "בן", "אלעזר"]) else
  if p = «rav-bivi» then decide ((attribution18.drop 1).take 2 = ["רב", "ביבי"]) else
  false

theorem geographicException (land : Prop) (domestic : Prop) (jubilee : Prop) : (participant «rabbi-shimon-b-elazar» = true ∧
     participant «rav-bivi» = true) ∧
    (land ∧ ¬jubilee ∧ ¬blocked «shimon-bar-yochai» land domestic jubilee ↔ land ∧ ¬domestic ∧ ¬jubilee) := by
  refine ⟨by decide, ?_⟩
  unfold blocked at *
  grind

theorem movableAnalogy (jubilee : Prop) : (participant «rabbi-shimon-b-elazar» = true ∧
     participant «rav-bivi» = true) ∧
    (blocked «shimon-bar-yochai» True False jubilee ↔ blocked «shimon-bar-yochai» False True jubilee) := by
  refine ⟨by decide, ?_⟩
  unfold blocked at *
  grind

end Talmud.JubileeLand
