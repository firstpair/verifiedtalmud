import VerifiedTalmud.Catalog
/-! 9:4:1. The first flag says the charge is eating the offering, the second selects Rabbi Eliezer’s view; the alternative charge is entering the Sanctuary while impure. The mishna exempts those who ate from karet. Rabbi Eliezer exempts them even for entering the Sanctuary, since the offering came in impurity; the first tanna does not extend the exemption that far. -/
namespace Talmud.ImpurePesachAndEnteringTheSanctuary
open Catalog

def words : List String := ["משנה:", "הַפֶּסַח", "שֶׁבָּא", "בְטוּמְאָה", "לֹא", "יֹאכְלוּ", "מִמֶּנּוּ", "זָבִין", "וְזָבוֹת", "נִדּוֹת", "וְיוֹלְדוֹת.", "וְאִם", "אָכְלוּ", "פְּטוּרִים", "מִכָּרֵת", "וְרִבִּי", "אֱלִיעֶזֶר", "פּוֹטֵר", "אַף", "עַל", "בִּיאַת", "מִקְדָּשׁ:"]

abbrev karetLiable (forEating eliezerView : Bool) : Bool := !forEating && !eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 3 = ["וְרִבִּי", "אֱלִיעֶזֶר", "פּוֹטֵר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 4 = ["וְאִם", "אָכְלוּ", "פְּטוּרִים", "מִכָּרֵת"]) ∧
    (karetLiable true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 7 = ["וְרִבִּי", "אֱלִיעֶזֶר", "פּוֹטֵר", "אַף", "עַל", "בִּיאַת", "מִקְדָּשׁ:"]) ∧
    (karetLiable f true = false ∧ karetLiable false false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ImpurePesachAndEnteringTheSanctuary
