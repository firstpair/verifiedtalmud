import VerifiedTalmud.Catalog
/-! 32b:11–12. Torah, good deeds, prayer and occupation: four in all. “Be strong” refers to Torah and “be courageous” to good deeds. The first flag marks Torah, the second the word “be strong”. -/
namespace Talmud.FourThingsNeedBolstering
open Catalog

def paragraph11 : List String := ["ת\"ר", "ארבעה", "צריכין", "חזוק", "ואלו", "הן", "תורה", "ומעשים", "טובים", "תפלה", "ודרך", "ארץ"]
def paragraph12 : List String := ["תורה", "ומעשים", "טובים", "מנין", "שנא'", "(יהושע", "א,", "ז)", "רק", "חזק", "ואמץ", "מאד", "לשמור", "ולעשות", "ככל", "התורה", "חזק", "בתורה", "ואמץ", "במעשים", "טובים"]

def words : List String := paragraph11 ++ paragraph12
abbrev bolstered (items : List String) : Nat := items.length
abbrev bolsteredBy (torah chazak : Bool) : Bool := torah == chazak

theorem textualCase  :
    ((words.drop 1).take 3 = ["ארבעה", "צריכין", "חזוק"]) ∧
    (bolstered ["תורה", "מעשים טובים", "תפלה", "דרך ארץ"] = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 5 = ["חזק", "בתורה", "ואמץ", "במעשים", "טובים"]) ∧
    (bolsteredBy true true = true ∧ bolsteredBy false false = true ∧ bolsteredBy false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourThingsNeedBolstering
