import VerifiedTalmud.Catalog
/-! 4:1:12. Among the three listed interruptions to the reading cycle, adding the New Moon changes the decision exactly when neither of the two festivals already calls for an interruption. The model does not require a calendar overlap. Even when exactly one of two possible occasions is present, the shared conclusion about interruption is insufficient to identify which special reading replaces the usual one. -/
namespace Talmud.HelboAndTheInterruptedReading
open Catalog

def words : List String := ["יִרְמְיָה", "סַפְרָא", "שְׁאִיל", "לְרַב", "יִרְמְיָה.", "רֹאשׁ", "חוֹדֶשׁ", "שְׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת", "בַּמֶּה", "קוֹרִין.", "אָמַר", "לֵיהּ.", "קוֹרִין", "בְּרֹאשׁ", "חוֹדֶשׁ.", "אָמַר", "רִבִּי", "חֶלְבּוֹ", "קוֹמֵי", "רִבִּי", "אִימִּי.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "לַכֹּל", "מַפְסִיקִין.", "לְרָאשֵׁי", "חֳדָשִׁים", "לַחֲנוּכָּה", "וּלְפוּרִים."]

def interrupts (newMoon lights lots : Bool) := newMoon || lights || lots

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 18).take 2 = ["רִבִּי", "חֶלְבּוֹ"]) else
  if p = «rabbi-ammi» then decide ((words.drop 21).take 2 = ["רִבִּי", "אִימִּי."]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 5).take 5 = ["רֹאשׁ", "חוֹדֶשׁ", "שְׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת"] ∧
     (words.drop 14).take 3 = ["קוֹרִין", "בְּרֹאשׁ", "חוֹדֶשׁ."] ∧
     (words.drop 28).take 4 = ["לְרָאשֵׁי", "חֳדָשִׁים", "לַחֲנוּכָּה", "וּלְפוּרִים."]) ∧
    (interrupts true h p ≠ interrupts false h p ↔ h = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 26).take 2 = ["לַכֹּל", "מַפְסִיקִין."] ∧
     (words.drop 28).take 4 = ["לְרָאשֵׁי", "חֳדָשִׁים", "לַחֲנוּכָּה", "וּלְפוּרִים."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a, f (interrupts a (!a) false) = a) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.HelboAndTheInterruptedReading
