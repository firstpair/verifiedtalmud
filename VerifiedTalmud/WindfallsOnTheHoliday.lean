import VerifiedTalmud.Catalog
/-! 4:9:8. The first flag says the fruit fell before the holiday; the second that this is known. When the time is known, fruit fallen before is permitted and fruit fallen on the holiday forbidden. The first flag says the time of falling is known. Both known cases are agreed, so the dispute concerns only fruit whose time of falling is unknown. -/
namespace Talmud.WindfallsOnTheHoliday
open Catalog

def words : List String := ["וְאוֹכְלִין", "מִתַּחַת", "הַנְּשָׁרִים.", "מַה", "נָן", "קַיָימִין.", "אִם", "בְּשֶׁנָּשְׁרוּ", "מֵעֶרֶב", "יוֹם", "טוֹב.", "דִּבְרֵי", "הַכֹּל", "מוּתָּר.", "אִם", "בְּשֶׁנָּשְׁרוּ", "בְיוֹם", "טוֹב.", "דִּבְרֵי", "הַכֹּל", "אָסוּר.", "אֶלָּא", "כִי", "נָן", "קַיָימִין.", "בִּסְתָם."]

abbrev windfallPermitted (fellBeforeHoliday known : Bool) : Bool := known && fellBeforeHoliday
abbrev agreedCase (known fellBeforeHoliday : Bool) : Bool := known

theorem textualCase (b : Bool) :
    ((words.drop 6).take 8 = ["אִם", "בְּשֶׁנָּשְׁרוּ", "מֵעֶרֶב", "יוֹם", "טוֹב.", "דִּבְרֵי", "הַכֹּל", "מוּתָּר."]) ∧
    (windfallPermitted b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 21).take 5 = ["אֶלָּא", "כִי", "נָן", "קַיָימִין.", "בִּסְתָם."]) ∧
    (agreedCase false b = false ∧ agreedCase true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WindfallsOnTheHoliday
