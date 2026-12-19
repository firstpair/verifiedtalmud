import VerifiedTalmud.Catalog
/-! 4:7:3. Take sanctity of the Jubilee year as a premise. Formalize the interpretive transfer to the crop as an additional conditional. It is exactly what excludes a holy year with ordinary produce. The transfer excludes one combination of states. A converse about other years needs another premise, as the reverse implication can fail in a logical model. -/
namespace Talmud.TheYearAndItsProduce
open Catalog

def words : List String := ["כְּתִיב", "כִּי", "יוֹבֵל", "הִיא", "קוֹדֶשׁ", "תִּהְיֶה", "לָכֶם", "וְגוֹמֵר.", "מַה", "הִיא", "קוֹדֶשׁ", "אַף", "תְּבוּאָתָהּ", "קוֹדֶשׁ."]

def carries (year produce : Prop) := year → produce

theorem textualCase (Y P : Prop) :
    ((words.drop 1).take 7 = ["כִּי", "יוֹבֵל", "הִיא", "קוֹדֶשׁ", "תִּהְיֶה", "לָכֶם", "וְגוֹמֵר."] ∧
     (words.drop 8).take 6 = ["מַה", "הִיא", "קוֹדֶשׁ", "אַף", "תְּבוּאָתָהּ", "קוֹדֶשׁ."]) ∧
    (Y → (carries Y P ↔ P)) := by
  refine ⟨by decide, ?_⟩
  intro y
  exact ⟨fun f => f y, fun p _ => p⟩

theorem consequence  :
    ((words.drop 8).take 6 = ["מַה", "הִיא", "קוֹדֶשׁ", "אַף", "תְּבוּאָתָהּ", "קוֹדֶשׁ."]) ∧
    ((∀ y p : Prop, carries y p → ¬ (y ∧ ¬p)) ∧ carries False True ∧ ¬ carries True False) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ _ f h => h.2 (f h.1), fun h => False.elim h, fun f => f trivial⟩

end Talmud.TheYearAndItsProduce
