import VerifiedTalmud.Catalog
/-! 76a:10–12. The Gemara proposes the reverse of the mishna: where the owner bears responsibility the animal has not left his domain, so the thief is exempt. Rabbi Shimon is the Tanna, taken as Rabbi Shimon bar Yoḥai. The flags mark responsibility and slaughter. Then consecration removed the animal from the thief’s domain, as a sale would, and he should pay fourfold or fivefold. -/
namespace Talmud.ConsecratedAfterTheTheft
open Catalog

def paragraph10 : List String := ["רבי", "שמעון", "אומר", "וכו':", "אמרי", "נהי", "דסבר", "ר\"ש", "מה", "לי", "מכרו", "להדיוט", "מה", "לי", "מכרו", "לשמים", "איפכא", "מיבעי", "ליה"]
def paragraph11 : List String := ["קדשים", "שחייב", "באחריותן", "פטור", "דאכתי", "לא", "נפק", "מרשותיה"]
def paragraph12 : List String := ["קדשים", "שאינו", "חייב", "באחריותן", "חייב", "דמפקי", "ליה", "מרשותיה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev payFour (responsible slaughtered : Bool) := slaughtered && !responsible

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["רבי", "שמעון", "אומר"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 8 = ["קדשים", "שחייב", "באחריותן", "פטור", "דאכתי", "לא", "נפק", "מרשותיה"]) ∧
    (payFour r s = true ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 5 = ["קדשים", "שאינו", "חייב", "באחריותן", "חייב"]) ∧
    (payFour false true = true ∧ payFour true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedAfterTheTheft
