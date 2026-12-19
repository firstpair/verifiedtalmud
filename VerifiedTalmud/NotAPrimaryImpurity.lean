import VerifiedTalmud.Catalog
/-! 1:7:4. Impure by the dead. Not a primary source. -/
namespace Talmud.NotAPrimaryImpurity
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "טְמֵא", "מֵת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בּטְמֵא", "מֵת.", "מָאן", "דְּאָמַר.", "טְמֵא", "מֵת.", "בִּכְלֵי", "שֶׁטֶף.", "מָאן", "דְּאָמַר.", "בִּטְמֵא", "מֵת.", "בִּכְלֵי", "מַתָּכוֹת.", "מַה", "טַעֲמָא.", "וְכֹל", "כְּלִי", "פָתוּחַ", "וגו׳", "טָמֵא", "הוּא.", "[הוּא]", "טָמֵא", "[וְ]אֵינוֹ", "נַעֲשֶׂה", "אַב", "הַטּוּמְאָה", "לְטַמֵּא."]

abbrev primary3908 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "טְמֵא", "מֵת."]) ∧
    (primary3908 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["[הוּא]", "טָמֵא", "[וְ]אֵינוֹ", "נַעֲשֶׂה", "אַב", "הַטּוּמְאָה", "לְטַמֵּא."]) ∧
    (primary3908 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAPrimaryImpurity
