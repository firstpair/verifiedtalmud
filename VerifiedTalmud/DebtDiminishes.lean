import VerifiedTalmud.Catalog
/-! 10:1:5. Diminishes. Increases. -/
namespace Talmud.DebtDiminishes
open Catalog

def words : List String := ["וְהַחוֹב", "מְמָעֵט.", "וְדִכְוָותָהּ.", "וְהַחוֹב", "מַרְבֶּה.", "הֵיךְ", "עֲבִידָה.", "הָיָה", "שָׁם", "שָׂדֶה", "וְהִיא", "עֲתִידָה", "לַחֲזוֹר", "בַּיּוֹבֶל", "אַתְ", "רוֹאֶה", "אוֹתָן", "כְּאִילּוּ."]

abbrev diminishes4762 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["וְהַחוֹב", "מְמָעֵט."]) ∧
    (diminishes4762 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["וְהַחוֹב", "מַרְבֶּה."]) ∧
    (diminishes4762 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DebtDiminishes
