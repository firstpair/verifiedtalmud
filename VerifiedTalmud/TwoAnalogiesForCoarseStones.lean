import VerifiedTalmud.Catalog
/-! 4:1:5. Restrict to upper pieces, leaving ground contact untouched. Model thinning as allowing at most two and clearing as having no such cap. Exhibit the tension without deciding between the two sources. -/
namespace Talmud.TwoAnalogiesForCoarseStones
open Catalog

def words : List String := ["הָיְתָה", "שָׂדֵהוּ", "מְלֵיאָה", "גַסִּין", "תַּרְתֵּין", "מַתְנָיִין", "חָדָא", "אָמְרָה", "שָׁרֵי", "וְחָדָא", "אָמְרָה", "אָסוּר.", "הַמְּסַקֵּל", "שָׂדֵהוּ", "נוֹטֵל", "אֶת", "הָעֶלְיוֹנוֹת", "וּמַנִּיחַ", "אֶת", "הַנּוֹגְעוֹת", "בָּאָרֶץ", "הָדָא", "אָמְרָה", "שָׁרֵי.", "אֵי", "זֶהוּ", "הַמֵּידַל", "אַחַת", "אוֹ", "שְׁתַּיִם", "הָדָא", "אָמְרָה", "אָסוּר."]

abbrev inference (clearing : Bool) (count : Nat) : Prop := clearing = true ∨ count ≤ 2

theorem textualCase (n : Nat) :
    ((words.drop 12).take 12 = ["הַמְּסַקֵּל", "שָׂדֵהוּ", "נוֹטֵל", "אֶת", "הָעֶלְיוֹנוֹת", "וּמַנִּיחַ", "אֶת", "הַנּוֹגְעוֹת", "בָּאָרֶץ", "הָדָא", "אָמְרָה", "שָׁרֵי."] ∧
     (words.drop 24).take 9 = ["אֵי", "זֶהוּ", "הַמֵּידַל", "אַחַת", "אוֹ", "שְׁתַּיִם", "הָדָא", "אָמְרָה", "אָסוּר."]) ∧
    ((inference true n ∧ ¬ inference false n) ↔ 2 < n) := by
  refine ⟨by decide, ?_⟩
  simp [inference]

theorem consequence  :
    ((words.drop 4).take 8 = ["תַּרְתֵּין", "מַתְנָיִין", "חָדָא", "אָמְרָה", "שָׁרֵי", "וְחָדָא", "אָמְרָה", "אָסוּר."]) ∧
    (inference true 3 ∧ ¬ inference false 3) := by
  refine ⟨by decide, ?_⟩
  simp [inference]

end Talmud.TwoAnalogiesForCoarseStones
