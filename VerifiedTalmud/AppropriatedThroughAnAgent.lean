import VerifiedTalmud.Catalog
/-! 8:1:10. “Any word of criminality”; the flag says whether it was done through an agent. Appropriation through an agent. -/
namespace Talmud.AppropriatedThroughAnAgent
open Catalog

def words : List String := ["וּמַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "עַל", "כָּל", "דְּבַר", "פֶּשַׁע.", "וּמַה", "מְקַיְימִין", "דְּבֵית", "הִלֵּל", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "פֶּשַׁע.", "עַל", "כָּל", "דְּבַר", "פֶּשַׁע.", "תִּיפְתָּר", "שֶׁשָּׁלַח", "בּוֹ", "יָד", "עַל", "יְדֵי", "שָׁלִיחַ."]

abbrev liable2600 (byAgent : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["וּמַה", "טַעֲמוֹן", "דְּבֵית", "שַׁמַּי.", "עַל", "כָּל", "דְּבַר", "פֶּשַׁע."]) ∧
    (liable2600 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["תִּיפְתָּר", "שֶׁשָּׁלַח", "בּוֹ", "יָד", "עַל", "יְדֵי", "שָׁלִיחַ."]) ∧
    (liable2600 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AppropriatedThroughAnAgent
