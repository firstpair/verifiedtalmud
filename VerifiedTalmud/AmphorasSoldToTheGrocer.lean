import VerifiedTalmud.Catalog
/-! 1:3:3. The first flag marks that the host knows the other does not want the invitation, the second that he presses it anyway. The baraita forbids pressing only in that case, as a show of goodwill that is not meant. The same rule governs gifts: the flags mark that the giver knows the gift is unwanted and that he still multiplies it. Without that knowledge nothing is forbidden. -/
namespace Talmud.AmphorasSoldToTheGrocer
open Catalog

def words : List String := ["תַּנֵּי.", "לֹא", "יִשְׁלַח", "לוֹ", "חָבִיּוֹת", "מְכוּרוֹת", "לַחֶנְוָונִי", "מִפְּנֵי", "שֶׁהוּא", "כְּטוֹעֲנוֹ", "טַעֲנַת", "חִנָּם.", "לֹא", "יְסָרֵב", "אָדָם", "בַּחֲבֵירוֹ", "לְאָרְחוֹ", "בְּשָׁעָה", "שֶׁאֵינוֹ", "רוֹצֶה.", "לֹא", "יַרְבֶּה", "לוֹ", "בְתִקְרוֹבֶת", "בְּשָׁעָה", "שֶׁהוּא", "יוֹדֵעַ", "שֶׁאֵינוֹ", "מְבַקֵּשׁ.", "מָהוּ", "בְּתִקְרוֹבֶת.", "רְחִיץ", "בְּזָוִוי", "אוֹחֲרֵי.", "וּבִירוּשָׁלִַם", "הָיָה", "הוֹפֵךְ", "עִיכְלֵיהּ", "דִּימִינָא", "לִשְׂמָאלָא."]

abbrev pretense (knowsDeclines presses : Bool) := knowsDeclines && presses

theorem textualCase (p : Bool) :
    ((words.drop 12).take 7 = ["לֹא", "יְסָרֵב", "אָדָם", "בַּחֲבֵירוֹ", "לְאָרְחוֹ", "בְּשָׁעָה", "שֶׁאֵינוֹ"]) ∧
    (pretense true true = true ∧ pretense false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (k : Bool) :
    ((words.drop 20).take 8 = ["לֹא", "יַרְבֶּה", "לוֹ", "בְתִקְרוֹבֶת", "בְּשָׁעָה", "שֶׁהוּא", "יוֹדֵעַ", "שֶׁאֵינוֹ"]) ∧
    (pretense k false = false ∧ pretense true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.AmphorasSoldToTheGrocer
