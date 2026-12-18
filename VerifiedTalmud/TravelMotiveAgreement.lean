import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 14a:12-15. Rava confines the grooming dispute to a journey for additional gain and explains the agreement with Rabbi Yehuda at the extremes.
MODEL: Represent a single purpose by need, additional profit, or neither for touring. Require mutual exclusivity. The first flag selects Rabbi Yehuda rather than the sages in Rava’s explanation.
-/
namespace Talmud.TravelMotiveAgreement
open Catalog

def test (v w : Person) (r n g : Prop) := v=«rava» ∧ w=«rabbi-yehudah-b-ilai» ∧ (¬(n ∧ g) ∧ (n ∨ ¬r ∧ g))

def attribution13 : List String := ["מיתיבי", "אמר", "ר'", "נראין", "דברי", "ר'", "יהודה", "כשיצא", "שלא", "ברשות", "ודברי", "חכמים", "כשיצא", "ברשות", "מאי", "שלא", "ברשות", "אילימא", "לשוט", "והאמרת", "דברי", "הכל", "אסור", "ואלא", "למזונות", "והאמרת", "דברי", "הכל", "מותר", "אלא", "פשיטא", "להרויחא"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution13.drop 1).take 3 = ["אמר", "ר'", "נראין"]) else
  false

theorem criterion (n g : Prop) :
    (participant «rabi» = true) ∧
    (test «rava» «rabbi-yehudah-b-ilai» False n g ∧ ¬test «rava» «rabbi-yehudah-b-ilai» True n g ↔ g ∧ ¬n) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (n g : Prop) (q : ¬(n ∧ g)) :
    (participant «rabi» = true) ∧
    ((test «rava» «rabbi-yehudah-b-ilai» True n g ↔ test «rava» «rabbi-yehudah-b-ilai» False n g) ↔ ¬g) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.TravelMotiveAgreement
