import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WaterAndRoad
open Catalog

/- SOURCE: Bava Kamma 61a:10–11.
MODELING: Compare the same width measured in cubits under the stated watercourse exemption and the road measure attributed by Rava to Rabbi Eliezer. Each applies in its own case. -/

def water (width : Nat) := 8≤width

def road (p : Person) (width : Nat) := p=Person.eliezer ∧ 16≤width

def attribution10 : List String := ["תניא", "כוותיה", "דרב", "בד\"א", "בקולחת", "אבל", "בנכפפת", "ועצים", "מצויין", "לה", "אפילו", "עד", "מאה", "מיל", "חייב", "עברה", "נהר", "או", "שלולית", "שהם", "רחבים", "ח'", "אמות", "פטור:"]
def attribution11 : List String := ["דרך", "הרבים:", "מאן", "תנא", "אמר", "רבא", "ר\"א", "היא", "דתנן", "רבי", "אליעזר", "אומר", "שש", "עשרה", "אמות", "כדרך", "רה\"ר", "(פטור):"]

def participant (p : Person) : Bool :=
  if p = «rav» then decide ((attribution10.drop 2).take 1 = ["דרב"]) else
  if p = «rava» then decide ((attribution11.drop 5).take 1 = ["רבא"]) else
  false

theorem comparativeExemption (width : Nat) : (participant «rav» = true ∧
     participant «rava» = true) ∧
    (¬(water width ↔ road Person.eliezer width) ↔ 8≤width ∧ width<16) := by
  refine ⟨by decide, ?_⟩
  unfold water road at *
  grind

theorem scalingRelation (width : Nat) : (participant «rav» = true ∧
     participant «rava» = true) ∧
    (road Person.eliezer (2*width) ↔ water width) := by
  refine ⟨by decide, ?_⟩
  unfold water road at *
  grind

end Talmud.WaterAndRoad
