import VerifiedTalmud.Catalog
/-! 4:8:3. The classification concerns stopping this leak. With contact through wet material assumed for the inner repair, moving the repair outside changes the result. The reason supplied rules out an inside repair without the relevant wet contact. Under that implication, the entire cistern is affected exactly in the inside case. -/
namespace Talmud.TheSideOfTheWinepressLeak
open Catalog

def words : List String := ["גַּת", "שֶׁפְּקָקָהּ", "גּוֹי", "מִבִּפְנִים", "אֲסוּרָה", "וּמִבְּחוּץ", "מוּתֶּרֶת.", "שֶׁאֵי", "אֶיפְשַׁר", "שֶׁלֹּא", "הָיָה", "שָׁם", "שִׁיפָה", "אַחַת", "טְלוּלָה", "וְנוֹגֵעַ", "בָּהּ", "וּמְנַסֶּךְ", "כָּל", "הַבּוֹר."]

abbrev risk993 (inside wetContact : Bool) := inside && wetContact

theorem textualCase (w : Bool) :
    ((words.drop 0).take 7 = ["גַּת", "שֶׁפְּקָקָהּ", "גּוֹי", "מִבִּפְנִים", "אֲסוּרָה", "וּמִבְּחוּץ", "מוּתֶּרֶת."]) ∧
    (risk993 true w ≠ risk993 false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (i w : Bool) :
    ((words.drop 7).take 13 = ["שֶׁאֵי", "אֶיפְשַׁר", "שֶׁלֹּא", "הָיָה", "שָׁם", "שִׁיפָה", "אַחַת", "טְלוּלָה", "וְנוֹגֵעַ", "בָּהּ", "וּמְנַסֶּךְ", "כָּל", "הַבּוֹר."]) ∧
    ((i = true → w = true) → risk993 i w = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

end Talmud.TheSideOfTheWinepressLeak
