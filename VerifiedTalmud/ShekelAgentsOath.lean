import VerifiedTalmud.Catalog
/-! 58a:7. Rabbinic ordinance. Prevent contempt for consecrated items. -/
namespace Talmud.ShekelAgentsOath
open Catalog

def words : List String := ["אלא", "א\"ר", "אלעזר", "שבועה", "זו", "תקנת", "חכמים", "היא", "שלא", "יהו", "בני", "אדם", "מזלזלים", "בהקדשות:"]

abbrev oathRequired4433 (rabbinicOrdinance : Bool) : Bool := rabbinicOrdinance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 5 = ["שבועה", "זו", "תקנת", "חכמים", "היא"]) ∧
    (oathRequired4433 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 6 = ["שלא", "יהו", "בני", "אדם", "מזלזלים", "בהקדשות:"]) ∧
    (oathRequired4433 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShekelAgentsOath
