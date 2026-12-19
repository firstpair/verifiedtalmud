import VerifiedTalmud.Catalog
/-! 3:5:6. Did not possess. Sale void. -/
namespace Talmud.LaxBuyerPossession
open Catalog

def words : List String := ["וְהָתַנֵּי.", "הָמּוֹכֵר", "לַחֲבֵירוֹ", "וְנִתְעַצֵּל", "לוֹקֵחַ", "וְלֹא", "הֶחֱזִיק", "בָּהּ", "וְיָרַד", "הַמּוֹכֵר", "וְהֶחֱזִיק", "בָּהּ.", "בִּיטְּלָה", "הַחֲזָקָה", "אֶת", "הַמֶּכֶר", "וְאֶת", "הַמַּתָּנָה."]

abbrev sale5190 : Bool := false

theorem textualCase  :
    ((words.drop 3).take 5 = ["וְנִתְעַצֵּל", "לוֹקֵחַ", "וְלֹא", "הֶחֱזִיק", "בָּהּ"]) ∧
    (sale5190 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["בִּיטְּלָה", "הַחֲזָקָה", "אֶת", "הַמֶּכֶר", "וְאֶת", "הַמַּתָּנָה."]) ∧
    (sale5190 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaxBuyerPossession
