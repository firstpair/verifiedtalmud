import VerifiedTalmud.Catalog
/-! 10:1:4. Record only the two explicit comparisons with a cut onion. A count outside the examples means that the small-onion clause has not been invoked. Apply the taste rule of paragraph 1 in the absence of sufficient flavor from the skin. Sufficient outer flavor is independently decisive. -/
namespace Talmud.TheOnionTipAndTheOuterSkin
open Catalog

def words : List String := ["הֶעֱבִיר", "פְּטוּמָתוֹ", "כִמְחוּתָּךְ", "הוּא.", "הָיוּ", "שְׁנַיִם", "שְלֹשָׁה", "קְטַנִּים", "כִּמְחוּתָּכִין", "הֵן.", "הָדָא", "דְתֵימַר", "בְּשֶׁאֵין", "קְלִיפָתוֹ", "הַחִיצוֹנָה", "כְּדֵי", "לִיתֵּן", "טַעַם.", "אֲבָל", "אִם", "יֵשׁ", "בִּקְלִיפָה", "הַחִיצוֹנָה", "כְּדֵי", "לִיתֵּן", "טַעַם", "אָסוּר."]

abbrev likeCut1839 (tip : Bool) (small : Nat) := tip = true ∨ small = 2 ∨ small = 3
abbrev forbids1839 (tip outer inner : Bool) (small : Nat) := outer = true ∨ (likeCut1839 tip small ∧ inner = true)

theorem textualCase (n : Nat) :
    ((words.drop 0).take 10 = ["הֶעֱבִיר", "פְּטוּמָתוֹ", "כִמְחוּתָּךְ", "הוּא.", "הָיוּ", "שְׁנַיִם", "שְלֹשָׁה", "קְטַנִּים", "כִּמְחוּתָּכִין", "הֵן."]) ∧
    ((likeCut1839 true n ∧ ¬likeCut1839 false n) ↔ n ≠ 2 ∧ n ≠ 3) := by
  refine ⟨by decide, ?_⟩
  simp [likeCut1839]

theorem consequence (s i : Bool) (n : Nat) :
    ((words.drop 12).take 6 = ["בְּשֶׁאֵין", "קְלִיפָתוֹ", "הַחִיצוֹנָה", "כְּדֵי", "לִיתֵּן", "טַעַם."] ∧
     (words.drop 18).take 9 = ["אֲבָל", "אִם", "יֵשׁ", "בִּקְלִיפָה", "הַחִיצוֹנָה", "כְּדֵי", "לִיתֵּן", "טַעַם", "אָסוּר."]) ∧
    ((forbids1839 true s i n ∧ ¬forbids1839 false s i n) ↔ s = false ∧ i = true ∧ n ≠ 2 ∧ n ≠ 3) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> simp [forbids1839, likeCut1839]

end Talmud.TheOnionTipAndTheOuterSkin
