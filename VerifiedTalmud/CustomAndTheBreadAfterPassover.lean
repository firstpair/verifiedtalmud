import VerifiedTalmud.Catalog
/-! 2:2:2. Take the non-Jewish ownership case from the opening mishna. The coordinates track benefit and eating, with the local custom as the varying condition. Retain the supplied editorial brackets. The alternative expands permissible use without reversing the earlier permission to benefit. -/
namespace Talmud.CustomAndTheBreadAfterPassover
open Catalog

def words : List String := ["הלכה:", "הָא", "בָאֲכִילָה", "אָסוּר.", "מַתְנִיתָא", "בְמָקוֹם", "שֶׁלֹּא", "נָהֲגוּ", "לוֹכַל", "פַּת", "גּוֹיִם.", "[אֲבָל", "בְּמָקוֹם", "שֶׁנָּהֲגוּ", "לֶאֱכֹל", "פַּת", "גּוֹיִם]", "מוּתָּר", "אֲפִילוּ", "בַּאֲכִילָה."]

abbrev uses1151 (custom : Bool) := (true,custom)

theorem textualCase (c : Bool) :
    ((words.drop 1).take 19 = ["הָא", "בָאֲכִילָה", "אָסוּר.", "מַתְנִיתָא", "בְמָקוֹם", "שֶׁלֹּא", "נָהֲגוּ", "לוֹכַל", "פַּת", "גּוֹיִם.", "[אֲבָל", "בְּמָקוֹם", "שֶׁנָּהֲגוּ", "לֶאֱכֹל", "פַּת", "גּוֹיִם]", "מוּתָּר", "אֲפִילוּ", "בַּאֲכִילָה."]) ∧
    ((uses1151 c).1 ≠ (uses1151 c).2 ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    ((words.drop 11).take 9 = ["[אֲבָל", "בְּמָקוֹם", "שֶׁנָּהֲגוּ", "לֶאֱכֹל", "פַּת", "גּוֹיִם]", "מוּתָּר", "אֲפִילוּ", "בַּאֲכִילָה."]) ∧
    ((uses1151 true).1 = (uses1151 false).1 ∧ (uses1151 true).2 ≠ (uses1151 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CustomAndTheBreadAfterPassover
