import VerifiedTalmud.Catalog
/-! 10:5:5. Assume removal one piece at a time in both cases. Represent compliance with the preceding measure by an inclusive bound. Test that restriction alone. The first amount above the bound supplies a counterexample for retained pieces. No conversion of units is required. -/
namespace Talmud.KeepingOrDiscardingTheScoopedPieces
open Catalog

def words : List String := ["וְתַנֵּי", "כֵן", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "בִּזְמַן", "שֶׁשּׁוֹלֶה", "רִאשׁוֹן", "רִאשׁוֹן", "וּמַנִּיחַ", "לְפָנָיו", "שֶׁמּוּתָּר", "לַעֲשׂוֹת", "כְּסֶדֶר", "הַזֶּה.", "אֲבָל", "אִם", "הָיָה", "שׁוֹלֶה", "רִאשׁוֹן", "רִאשׁוֹן", "וּמַנִּיחַ", "לַאֲחָרָיו", "אֲפִילוּ", "יוֹתֵר", "מִכְּסֶדֶר", "הַזֶּה", "מוּתָּר."]

abbrev allowed1840 (keep : Bool) (amount bound : Nat) := keep = false ∨ amount ≤ bound

theorem textualCase (n b : Nat) :
    ((words.drop 5).take 10 = ["בִּזְמַן", "שֶׁשּׁוֹלֶה", "רִאשׁוֹן", "רִאשׁוֹן", "וּמַנִּיחַ", "לְפָנָיו", "שֶׁמּוּתָּר", "לַעֲשׂוֹת", "כְּסֶדֶר", "הַזֶּה."] ∧
     (words.drop 15).take 13 = ["אֲבָל", "אִם", "הָיָה", "שׁוֹלֶה", "רִאשׁוֹן", "רִאשׁוֹן", "וּמַנִּיחַ", "לַאֲחָרָיו", "אֲפִילוּ", "יוֹתֵר", "מִכְּסֶדֶר", "הַזֶּה", "מוּתָּר."]) ∧
    ((allowed1840 false n b ∧ ¬allowed1840 true n b) ↔ b < n) := by
  refine ⟨by decide, ?_⟩
  simp [allowed1840]

theorem consequence (k : Bool) (b : Nat) :
    ((words.drop 21).take 7 = ["וּמַנִּיחַ", "לַאֲחָרָיו", "אֲפִילוּ", "יוֹתֵר", "מִכְּסֶדֶר", "הַזֶּה", "מוּתָּר."]) ∧
    ((∀ extra, allowed1840 k (b + extra) b) ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    rcases h 1 with h|h
    · exact h
    · omega
  · intro h n; exact Or.inl h

end Talmud.KeepingOrDiscardingTheScoopedPieces
