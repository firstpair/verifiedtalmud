import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6a:10. At 6a:8 the views require three, two or one. The baraita requires three, as for judgment. Rav Aha son of Rav Ika, and some say Rabbi Yeimar bar Shelamya, reads the requirement of two as a requirement of witnesses, so even one judge suffices. -/
namespace Talmud.MediationByThree
open Catalog

def words : List String := ["תנו", "רבנן", "כשם", "שהדין", "בשלשה", "כך", "ביצוע", "בשלשה"]

def context6ap8 : List String := ["לימא", "תלתא", "תנאי", "בפשרה", "דמר", "סבר", "בשלשה", "ומר", "סבר", "בשנים", "ומר", "סבר", "ביחיד", "אמר", "רב", "אחא", "בריה", "דרב", "איקא", "ואיתימא", "רבי", "יימר", "בר", "שלמיא", "מאן", "דאמר", "תרי", "אפילו", "חד", "נמי", "והאי", "דקאמר", "תרי", "כי", "היכי", "דליהוו", "עליה", "סהדי"]
abbrev suffices2159 (required judges : Nat) := required ≤ judges
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((context6ap8.drop 14).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-yeimar-b-shelemya» then decide ((context6ap8.drop 20).take 4 = ["רבי", "יימר", "בר", "שלמיא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     (words.drop 2).take 6 = ["כשם", "שהדין", "בשלשה", "כך", "ביצוע", "בשלשה"]) ∧
    ((suffices2159 2 n ∧ ¬ suffices2159 3 n) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold suffices2159
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-yeimar-b-shelemya» = true ∧
     (words.drop 5).take 3 = ["כך", "ביצוע", "בשלשה"]) ∧
    (0 < n → ((suffices2159 1 n ∧ ¬ suffices2159 3 n) ↔ n = 1 ∨ n = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold suffices2159
  omega

end Talmud.MediationByThree
