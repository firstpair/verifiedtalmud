import VerifiedTalmud.Catalog
/-! 2:4:5. Use the two seasonal intervals as given, leaving precise transition dates unspecified. North corresponds to the first interval. The reconciliation pairs opposite directions with opposite intervals. Reversing direction alone changes the result. -/
namespace Talmud.NorthernAndSouthernCrescentReports
open Catalog

def words : List String := ["לִצְפוֹנָהּ", "לִדְרוֹמָהּ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "לִצְפוֹנָהּ", "דְּבָרָיו", "קַיָימִין.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "לִדְרוֹמָהּ", "דְּבָרָיו", "קַיָימִין.", "מָאן", "דְּאָמַר", "לִצְפוֹנָהּ", "דְּבָרָיו", "קַיָימִין.", "מִן", "טֵבֵת", "וְעַד", "תַּמּוּז.", "מָאן", "דְּאָמַר", "לִדְרוֹמָהּ", "דְּבָרָיו", "קַיָימִין.", "מִן", "תַּמּוּז", "וְעַד", "טֵבֵת."]

abbrev accepts71 (tevetToTammuz north : Bool) := tevetToTammuz == north

theorem textualCase (t : Bool) :
    ((words.drop 16).take 7 = ["לִצְפוֹנָהּ", "דְּבָרָיו", "קַיָימִין.", "מִן", "טֵבֵת", "וְעַד", "תַּמּוּז."] ∧
     (words.drop 25).take 7 = ["לִדְרוֹמָהּ", "דְּבָרָיו", "קַיָימִין.", "מִן", "תַּמּוּז", "וְעַד", "טֵבֵת."]) ∧
    (accepts71 t true = t ∧ accepts71 t false = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t n : Bool) :
    ((words.drop 2).take 6 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "לִצְפוֹנָהּ", "דְּבָרָיו", "קַיָימִין."] ∧
     (words.drop 8).take 6 = ["אִית", "תַּנָּיֵי", "תַנֵּי.", "לִדְרוֹמָהּ", "דְּבָרָיו", "קַיָימִין."]) ∧
    (accepts71 t n = accepts71 (!t) (!n) ∧ accepts71 t n ≠ accepts71 t (!n)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.NorthernAndSouthernCrescentReports
