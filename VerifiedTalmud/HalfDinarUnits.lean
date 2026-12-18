import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 37a:3. Huna’s award in the incident of Ḥanan is half a dinar.
MODEL: Arithmetic of independent half-dinar obligations, assuming tender in whole dinars at face value without change. No conclusion about valuation of a damaged coin.
-/
namespace Talmud.HalfDinarUnits
open Catalog

def exactTender (v : Person) (charges coins : Nat) :=
  v=«rav-huna» ∧ 2*coins=charges

def attribution3 : List String := ["חנן", "בישא", "תקע", "ליה", "לההוא", "גברא", "אתא", "לקמיה", "דרב", "הונא", "א\"ל", "זיל", "הב", "ליה", "פלגא", "דזוזא", "הוה", "ליה", "זוזא", "מכא", "בעי", "למיתבה", "ליה", "מיניה", "פלגא", "דזוזא", "לא", "הוה", "משתקיל", "ליה", "תקע", "ליה", "אחרינא", "ויהביה", "נהליה:"]

def participant (p : Person) : Bool :=
  if p = «hanan-the-wicked» then decide ((attribution3.drop 0).take 2 = ["חנן", "בישא"]) else
  false

theorem parity (n : Nat) :
    (participant «hanan-the-wicked» = true) ∧
    ((∃ c, exactTender «rav-huna» n c) ↔ n%2=0) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨c,h⟩; unfold exactTender at h; omega
  · intro h; exact ⟨n/2,rfl,by omega⟩

theorem pool (a b : Nat) (h : ¬∃ c, exactTender «rav-huna» a c) (k : ¬∃ c, exactTender «rav-huna» b c) :
    (participant «hanan-the-wicked» = true) ∧
    (exactTender «rav-huna» (a+b) (a/2+b/2+1)) := by
  refine ⟨by decide, ?_⟩
  rw [(parity a).2] at h; rw [(parity b).2] at k; simp [exactTender]; omega

end Talmud.HalfDinarUnits
