import VerifiedTalmud.Catalog
/-! 9:6:5. Hold the first four descriptions false. Read the final clause as one compound case. The quotation does not state a disposition for these animals here. With no loss and no first two categories, the death and age clauses remain independent grounds for list membership. -/
namespace Talmud.FivePurificationOfferingDescriptions
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "וְולַד", "חַטָּאת", "וּתְמוּרַת", "חַטָּאת", "וְחַטָּאת", "שֶׁמֵּתוּ", "בְעָלֶיהָ", "וְשֶׁעִיבְּרָה", "שְׁנָתָהּ", "וְשֶׁאָבְדָה", "וְנִמְצֵאת", "בַּעֲלַת", "מוּם."]

abbrev listed1163 (offspring substitute ownerDied aged lost found blemish : Bool) := offspring || substitute || ownerDied || aged || (lost && found && blemish)

theorem textualCase (l f b : Bool) :
    ((words.drop 2).take 13 = ["וְולַד", "חַטָּאת", "וּתְמוּרַת", "חַטָּאת", "וְחַטָּאת", "שֶׁמֵּתוּ", "בְעָלֶיהָ", "וְשֶׁעִיבְּרָה", "שְׁנָתָהּ", "וְשֶׁאָבְדָה", "וְנִמְצֵאת", "בַּעֲלַת", "מוּם."]) ∧
    (listed1163 false false false false l f b = true ↔ l = true ∧ f = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> cases b <;> decide

theorem consequence (d a f b : Bool) :
    ((words.drop 6).take 9 = ["וְחַטָּאת", "שֶׁמֵּתוּ", "בְעָלֶיהָ", "וְשֶׁעִיבְּרָה", "שְׁנָתָהּ", "וְשֶׁאָבְדָה", "וְנִמְצֵאת", "בַּעֲלַת", "מוּם."]) ∧
    (listed1163 false false d a false f b = (d || a)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> cases f <;> cases b <;> decide

end Talmud.FivePurificationOfferingDescriptions
