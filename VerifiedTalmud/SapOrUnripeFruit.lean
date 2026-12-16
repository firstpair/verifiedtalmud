import VerifiedTalmud.Catalog
/-! 7:2:6. The preceding discussion concerns setting curds. Compare treating the sap itself as fruit with treating the unripe fruit as the relevant fruit. Keep the interpretation fixed. The text permits benefit from heave and forbids benefit from orlah. -/
namespace Talmud.SapOrUnripeFruit
open Catalog

def words : List String := ["שְׂרָף", "פֵּירִי", "פַּגִּין", "פֵּירֵי.", "וְאִין", "תֵּימַר", "שְׂרָף", "פֵּירִי", "עָשָׂה", "כֵן", "בִּתְרוּמָה", "אָסוּר.", "וְאִין", "תֵּימַר", "פַּגִּין", "פֵּירֵי", "עָשָׂה", "כֵן", "בִּתְרוּמָה", "מוּתָּר.", "לָמָּה", "שֶּׁהַנָּיַית", "תְּרוּמָה", "מוּתֶּרֶת", "וַהַנָּיַית", "עָרְלָה", "אֲסוּרָה."]

abbrev curds1202 (heave sapItself : Bool) := heave && !sapItself

theorem textualCase (s : Bool) :
    ((words.drop 4).take 16 = ["וְאִין", "תֵּימַר", "שְׂרָף", "פֵּירִי", "עָשָׂה", "כֵן", "בִּתְרוּמָה", "אָסוּר.", "וְאִין", "תֵּימַר", "פַּגִּין", "פֵּירֵי", "עָשָׂה", "כֵן", "בִּתְרוּמָה", "מוּתָּר."]) ∧
    (curds1202 true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 12).take 15 = ["וְאִין", "תֵּימַר", "פַּגִּין", "פֵּירֵי", "עָשָׂה", "כֵן", "בִּתְרוּמָה", "מוּתָּר.", "לָמָּה", "שֶּׁהַנָּיַית", "תְּרוּמָה", "מוּתֶּרֶת", "וַהַנָּיַית", "עָרְלָה", "אֲסוּרָה."]) ∧
    (curds1202 true s ≠ curds1202 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SapOrUnripeFruit
