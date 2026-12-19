import VerifiedTalmud.Catalog
/-! 1:1:8. No. Asked. -/
namespace Talmud.NoWeighingAgainstSecondTithe
open Catalog

def words : List String := ["וְלֹא", "שׁוֹקְלִין", "כְּנֶגְדּוֹ", "מָעוֹת", "אֲפִילוּ", "סֶלַע", "שֶׁלְחוּלִין", "לַעֲשׂוֹת", "סֶלַע", "שֶּׁלְמַעֲשֵׂר", "שֵׁנִי.", "הָיָה", "לוֹ", "סֶלַע", "שֶּׁלְמַעֲשֵׂר", "וְהִיא", "מְסוּיֶימֶת", "לוֹ", "מַהוּ", "שֶׁיִּשְׁקוֹל", "כְּנֶגֶד", "הַסֶּלַע", "שֶּׁלְמַעֲשֵׂר", "שֵׁינִי", "אֲחֶרֶת", "וּתְהֵא", "מְסוּיֶימֶת", "לוֹ.", "הָאַחִין", "שֶׁחָלְקוּ", "מַהוּ", "שֶׁיִּשְׁקְלוּ", "זֶה", "כְנֶגֶד", "זֶה."]

abbrev weigh3679 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["וְלֹא", "שׁוֹקְלִין", "כְּנֶגְדּוֹ", "מָעוֹת"]) ∧
    (weigh3679 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["הָאַחִין", "שֶׁחָלְקוּ", "מַהוּ", "שֶׁיִּשְׁקְלוּ", "זֶה", "כְנֶגֶד", "זֶה."]) ∧
    (weigh3679 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoWeighingAgainstSecondTithe
