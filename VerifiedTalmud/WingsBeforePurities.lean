import VerifiedTalmud.Catalog
/-! 2:3:6. Stages are numbered in Rebbi Isaac ben Eleazar’s order: wings, smells, pushings, purities, tithes. The baraita brings the candidate near for wings first and only afterwards teaches purities. Every stage from wings through tithes is one of the five he lists, numbered one to five. -/
namespace Talmud.WingsBeforePurities
open Catalog

def words : List String := ["תַּנִּי", "מְקָרְיבִן", "לִכְנָפַיִם", "וְאַחַר", "כָּךְ", "מְלַמְּדִין", "לְטָהֳרוֹת.", "אָמַר", "רִבִּי", "יִצְחָק", "בְּרִבִּי", "לָעְזָר", "כְּנָפַיִים", "מַדָּפוֹת", "הַסָּטוֹת", "טָהֳרוֹת", "מַעְשְׂרוֹת."]

abbrev wings : Nat := 1
abbrev purities : Nat := 4
abbrev tithes : Nat := 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 7).take 5 = ["אָמַר", "רִבִּי", "יִצְחָק", "בְּרִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 0).take 6 = ["תַּנִּי", "מְקָרְיבִן", "לִכְנָפַיִם", "וְאַחַר", "כָּךְ", "מְלַמְּדִין"]) ∧
    (k ≤ wings → k < purities) := by
  refine ⟨by decide, ?_⟩
  unfold wings purities
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 12).take 4 = ["כְּנָפַיִים", "מַדָּפוֹת", "הַסָּטוֹת", "טָהֳרוֹת"]) ∧
    (wings ≤ k ∧ k ≤ tithes → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) := by
  refine ⟨by decide, ?_⟩
  unfold wings tithes
  omega

end Talmud.WingsBeforePurities
