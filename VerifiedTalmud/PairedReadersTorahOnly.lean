import VerifiedTalmud.Catalog
/-! 5:3:9. A true flag marks the reading from the Prophets and a false flag the reading from the Torah. His contrast again sets the Torah against the Prophets. The model records only that the two readings receive different answers. -/
namespace Talmud.PairedReadersTorahOnly
open Catalog

def words : List String := ["תַּנִּי", "שְׁנַיִם", "קוֹרִין", "בַּתּוֹרָה", "וְאֵין", "שְׁנַיִם", "מַפְטִירִין", "בְּנָבִיא.", "אָמַר", "רִבִּי", "עוּלָּא", "קְרוּיוֹת", "בַּתּוֹרָה", "וְאֵין", "קְרוּיוֹת", "בְּנָבִיא."]

abbrev pairPermitted (prophet : Bool) := !prophet

def inPassage (p : Person) : Bool :=
  if p = «rebbi-ulla» then decide ((words.drop 10).take 1 = ["עוּלָּא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rebbi-ulla» = true ∧
     (words.drop 1).take 6 = ["שְׁנַיִם", "קוֹרִין", "בַּתּוֹרָה", "וְאֵין", "שְׁנַיִם", "מַפְטִירִין"]) ∧
    (pairPermitted p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rebbi-ulla» = true ∧
     (words.drop 11).take 4 = ["קְרוּיוֹת", "בַּתּוֹרָה", "וְאֵין", "קְרוּיוֹת"]) ∧
    (pairPermitted a ≠ pairPermitted b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PairedReadersTorahOnly
