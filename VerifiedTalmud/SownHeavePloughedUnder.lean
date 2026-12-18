import VerifiedTalmud.Catalog
/-! 9:1:2. The flag says whether it was in error. They fined him: his field is lost to the heave. -/
namespace Talmud.SownHeavePloughedUnder
open Catalog

def words : List String := ["הלכה:", "הַזּוֹרֵעַ", "תְּרוּמָה", "שׁוֹגֵג", "יוּפַּךְ", "כו׳.", "לֹא", "מִסְתַּבְּרָא", "דְלָא", "חִילוּפִין", "קָנְסוּ", "בוֹ", "שֶׁתִּיבָּטֵל", "שָׂדֵהוּ", "עַל", "גַּב", "תְּרוּמָה."]

abbrev ploughed2621 (inError : Bool) : Bool := inError

theorem textualCase  :
    ((words.drop 0).take 6 = ["הלכה:", "הַזּוֹרֵעַ", "תְּרוּמָה", "שׁוֹגֵג", "יוּפַּךְ", "כו׳."]) ∧
    (ploughed2621 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["קָנְסוּ", "בוֹ", "שֶׁתִּיבָּטֵל", "שָׂדֵהוּ", "עַל", "גַּב", "תְּרוּמָה."]) ∧
    (ploughed2621 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SownHeavePloughedUnder
