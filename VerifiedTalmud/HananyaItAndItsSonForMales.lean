import VerifiedTalmud.Catalog
/-! 45b:14–15. The first flag marks a male parent, the second Ḥananya’s view. The baraita applies it to females only. Ḥananya applies it to males and females, so the mishna treating a father and son as “it and its offspring” is his. Ḥananya is left unnamed: the catalog has two entries for him. -/
namespace Talmud.HananyaItAndItsSonForMales
open Catalog

def paragraph14 : List String := ["אילימא", "אהרן", "ובניו", "דכותיה", "תייש", "ובנו", "מי", "נהיג", "והתניא", "אותו", "ואת", "בנו", "נוהג", "בנקבות", "ואינו", "נוהג", "בזכרים", "אלא", "תיישה", "ובנה", "דכוותה", "הכא", "כהנת", "ובנה", "כהנת", "בת", "עבודה", "היא"]
def paragraph15 : List String := ["לעולם", "אהרן", "ובניו", "דכוותה", "הכא", "תייש", "ובנו", "אמרי", "במערבא", "משמיה", "דר'", "יוסי", "בר", "אבין", "עדא", "אמרה", "חנניה", "היא", "דתניא", "אותו", "ואת", "בנו", "נוהג", "בנקבות", "ואינו", "נוהג", "בזכרים", "חנניה", "אומר", "נוהג", "בזכרים", "ובנקבות:"]

def words : List String := paragraph14 ++ paragraph15
abbrev appliesTo (male hananyaView : Bool) : Bool := !male || hananyaView

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 38).take 4 = ["דר'", "יוסי", "בר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 14).take 3 = ["ואינו", "נוהג", "בזכרים"]) ∧
    (appliesTo true false = false ∧ appliesTo false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 55).take 4 = ["חנניה", "אומר", "נוהג", "בזכרים"]) ∧
    (appliesTo m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HananyaItAndItsSonForMales
