import VerifiedTalmud.Catalog
/-! 2:7:2. The first flag says the sin depends on an inadvertent act; the second that the sinner is the anointed priest, whose liability does not depend on one. The word person includes the prince. Rebbi holds that the anointed priest too depends on an inadvertent act, which leads the passage to refine the reading. The purification offering atones and cleanses completely; the suspended guilt offering atones but leaves something over. -/
namespace Talmud.SuspendedGuiltOfferingForThePrince
open Catalog

def words : List String := ["הלכה:", "כָּל", "מִצְוֹת", "שֶׁבַּתּוֹרָה", "כול׳.", "אָשָׁם", "תָּלוּי", "הַיָּחִיד", "וְהַנָּשִׂיא", "חַיָיבִין", "כול׳.", "נֶפֶשׁ.", "לְרַבּוֹת", "הַנָּשִׂיא.", "יַרְבֶּה", "הַמָּשִׁיחַ.", "בְחָטְאָה", "בִּשְׁגָגָה.", "אֵת", "שֶׁהוּא", "בְשִׁגְּגַת", "הַמַּעֲשֶׂה.", "יָצָא", "מָשִׁיחַ", "שֶׁאֵינוֹ", "בְשִׁגְּגַת", "הַמַּעֲשֶׂה.", "וּכְרִבִּי", "דוּ", "אָמַר", "מָשִׁיחַ", "בְּשִׁגְּגַת", "מַעֲשֶׂה", "הוּא.", "אֵת", "שֶׁהוּא", "בְשִׁגְּגַת", "מַעֲשֶׂה", "לְכָל", "הַדְּבָרִים.", "יָצָא", "מָשִׁיחַ", "שֶׁאֵינוֹ", "בְשִׁגְּגַת", "מַעֲשֶׂה", "לְכָל", "הַדְּבָרִים.", "נֶפֶשׁ.", "לְרַבּוֹת", "הַנָּשִׂיא", "וּמָשִׁיחַ.", "הָכָא", "אַתָּ", "מַר.", "לְרַבּוֹת", "הַנָּשִׂיא.", "וָכָא", "אַתָּ", "מַר.", "לְרַבּוֹת", "מָשִׁיחַ.", "כַּחַטָּאת", "אָשָׁם.", "מַה", "חַטָּאת", "מְכַפֶּרֶת", "וּמְמָרֶקֶת.", "אַף", "אָשָׁם", "מְכַפֵּר", "וּמְמָרֵק.", "יָצָא", "אָשָׁם", "תָּלוּי", "שֶׁהוּא", "מְכַפֵּר", "וּמְשַׁיֵיר."]

abbrev bringsSuspended (inadvertentAct isAnointed : Bool) := inadvertentAct && !isAnointed
abbrev completeAtonement (atones leavesRemainder : Bool) := atones && !leavesRemainder

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 27).take 3 = ["וּכְרִבִּי", "דוּ", "אָמַר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 9 = ["אֵת", "שֶׁהוּא", "בְשִׁגְּגַת", "הַמַּעֲשֶׂה.", "יָצָא", "מָשִׁיחַ", "שֶׁאֵינוֹ", "בְשִׁגְּגַת", "הַמַּעֲשֶׂה."]) ∧
    (bringsSuspended i true = false ∧ bringsSuspended true false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 71).take 6 = ["יָצָא", "אָשָׁם", "תָּלוּי", "שֶׁהוּא", "מְכַפֵּר", "וּמְשַׁיֵיר."]) ∧
    (completeAtonement a true = false ∧ completeAtonement true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SuspendedGuiltOfferingForThePrince
