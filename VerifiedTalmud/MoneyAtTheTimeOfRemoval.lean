import VerifiedTalmud.Catalog
/-! 5:3:11. Read the question with the final fruit clause in the opening Mishnah. Shammai’s school requires money. Hillel’s school treats fruit and money alike for this step. Assume a successful conversion into money and keep all other removal conditions fixed. -/
namespace Talmud.MoneyAtTheTimeOfRemoval
open Catalog

def words : List String := ["מַה", "טַעֲמָא", "דְּבֵית", "שַׁמַּי.", "וְצַרְתָּ", "הַכֶּסֶף", "בִּלְבַד", "בְּיָדְךָ.", "מַה", "טַעֲמָא", "דְּבֵית", "הִלֵּל.", "אֲפִילוּ", "מְחַלְּלוֹ", "מַהוּ", "מוֹעִיל."]

abbrev ready1795 (shammai money exchanged : Bool) := !shammai || money || exchanged

theorem textualCase (m e : Bool) :
    ((words.drop 0).take 8 = ["מַה", "טַעֲמָא", "דְּבֵית", "שַׁמַּי.", "וְצַרְתָּ", "הַכֶּסֶף", "בִּלְבַד", "בְּיָדְךָ."] ∧
     (words.drop 8).take 8 = ["מַה", "טַעֲמָא", "דְּבֵית", "הִלֵּל.", "אֲפִילוּ", "מְחַלְּלוֹ", "מַהוּ", "מוֹעִיל."]) ∧
    (ready1795 true m e ≠ ready1795 false m e ↔ m = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

theorem consequence (s m : Bool) :
    ((words.drop 12).take 4 = ["אֲפִילוּ", "מְחַלְּלוֹ", "מַהוּ", "מוֹעִיל."]) ∧
    (ready1795 s m false ≠ ready1795 s m true ↔ s = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.MoneyAtTheTimeOfRemoval
