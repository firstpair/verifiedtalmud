import VerifiedTalmud.Catalog
/-! 5:1:5. The flags record the same place and the same time. Let w be the price as firewood and v the former value. The speaker is written Rabbi Ḥanina without further identification. -/
namespace Talmud.SanctuaryValueTimePlace
open Catalog

def words : List String := ["וְלֹא", "כֵן", "סָבְרִנָן", "מֵימַר", "אֵין", "לְהֶקְדֵּשׁ", "אֶלָּא", "מְקוֹמוֹ", "וְשַׁעְתּוֹ.", "אָמַר", "רִבִּי", "חֲנִינָא", "תִּיפְתָּר", "שֶׁחָרֵב", "אוֹתוֹ", "מָקוֹם", "וְלֹא", "מָצָא", "לְמוֹכְרוֹ", "אֶלָּא", "אֲפִילוּ", "בִדְמֵי", "עֵצִים."]

abbrev sameValue (samePlace sameTime : Bool) := samePlace && sameTime

theorem textualCase (p t : Bool) :
    ((words.drop 4).take 5 = ["אֵין", "לְהֶקְדֵּשׁ", "אֶלָּא", "מְקוֹמוֹ", "וְשַׁעְתּוֹ."]) ∧
    (sameValue p t = true ↔ p = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (w v : Nat) :
    ((words.drop 13).take 10 = ["שֶׁחָרֵב", "אוֹתוֹ", "מָקוֹם", "וְלֹא", "מָצָא", "לְמוֹכְרוֹ", "אֶלָּא", "אֲפִילוּ", "בִדְמֵי", "עֵצִים."]) ∧
    (w < v → w + (v - w) = v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SanctuaryValueTimePlace
