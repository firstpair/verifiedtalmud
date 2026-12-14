import VerifiedTalmud.Catalog
/-! 3:4:11. The verse joins the third day with keeping apart from a woman. That the saying grounds the immersion discussed in this halakhah is taken from the context. The Rabbi Aḥa in the chain is not linked. -/
namespace Talmud.AsAtTheBeginning
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוּדָה", "בַּר", "טִיטֻס", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר", "כַּתְּחִילָּה", "וְהָיוּ", "נְכוֹנִים", "לַיּוֹם", "הַשְּׁלִישִׁי", "אַל", "תִּגְּשׁוּ", "אֶל", "אִשָּׁה."]

abbrev prepared (day : Nat) (separated : Bool) := separated && decide (day = 3)
abbrev immersionNeeded (emission forTorah : Bool) := emission && forTorah

def inPassage (p : Person) : Bool :=
  if p = «rebbi-judah-b-titus» then decide ((words.drop 1).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "טִיטֻס"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 3 = ["בְשֵׁם", "רִבִּי", "אֶלְעָזָר"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-judah-b-titus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 11).take 4 = ["וְהָיוּ", "נְכוֹנִים", "לַיּוֹם", "הַשְּׁלִישִׁי"]) ∧
    (prepared 3 true = true ∧ prepared 3 false = false ∧ prepared 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rebbi-judah-b-titus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 15).take 3 = ["אַל", "תִּגְּשׁוּ", "אֶל"]) ∧
    (immersionNeeded e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AsAtTheBeginning
