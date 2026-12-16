import VerifiedTalmud.Catalog
/-! 1:3:1. Use the schools as collective speakers. The House of Hillel requires preparation in advance. Stove ashes count as prepared even without other dust. The schools agree on covering after the event. The two questions give different answers only in the absence of both listed sources of prepared material. -/
namespace Talmud.PreparedDustBeforeAndAfterTheEvent
open Catalog

def words : List String := ["משנה:", "הַשּׁוֹחֵט", "חַיָּה", "וָעוֹף", "בְּיוֹם", "טוֹב", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "יַחְפּוֹר", "בַּדֶּקֶר", "וִיכַסֶּה.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "לֹא", "יִשְׁחוֹט", "אֶלָּא", "אִם", "כֵּן", "הָיָה", "לוֹ", "עָפָר", "מוּכָן.", "וּמוֹדִין", "שֶׁאִם", "שָׁחַט", "שֶׁיַּחְפּוֹר", "בַּדֶּקֶר", "וִיכַסֶּה.", "שֶׁאֵפֶר", "כִּירָה", "מוּכָן."]

abbrev hillel1007 (already dust ashes : Bool) := already || dust || ashes

theorem textualCase (d a : Bool) :
    ((words.drop 12).take 12 = ["וּבֵית", "הִלֵּל", "אוֹמְרִים", "לֹא", "יִשְׁחוֹט", "אֶלָּא", "אִם", "כֵּן", "הָיָה", "לוֹ", "עָפָר", "מוּכָן."] ∧
     (words.drop 30).take 3 = ["שֶׁאֵפֶר", "כִּירָה", "מוּכָן."]) ∧
    (hillel1007 false d a = false ↔ d = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

theorem consequence (d a : Bool) :
    ((words.drop 24).take 6 = ["וּמוֹדִין", "שֶׁאִם", "שָׁחַט", "שֶׁיַּחְפּוֹר", "בַּדֶּקֶר", "וִיכַסֶּה."]) ∧
    (hillel1007 true d a ≠ hillel1007 false d a ↔ d = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.PreparedDustBeforeAndAfterTheEvent
