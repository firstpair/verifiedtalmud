import VerifiedTalmud.Catalog
/-! 8:1:1. Order the three entries as priest, wife and servant. Compare the opening group with the injury group, assuming no other disqualification. The last condition tracks relations after injury. Hold the group fixed and compare both possibilities for the later event. The servant’s permission remains constant. -/
namespace Talmud.ThreeSeatsAtTheTerumahTable
open Catalog

def words : List String := ["משנה:", "הֶעָרֵל", "וְכָל", "הַטְּמֵאִים", "לֹא", "יֹאכְלוּ", "בַתְּרוּמָה", "נְשֶׁיהֶם", "וְעַבְדֵיהֶם", "יֹאכְלוּ.", "פְּצוּעַ", "דַּכָּא", "וּכְרוּת", "שָׁפְכָה", "הֵן", "וְעַבְדֵיהֶן", "יֹאכְלוּ", "וּנְשֵׁיהֶן", "לֹא", "יֹאכְלוּ.", "וְאִם", "לֹא", "יְדָעָהּ", "מִשֶּׁנַּעֲשָׁה", "פְצוּעַ", "דַּכָּא", "וּכְרוּת", "שָׁפְכָה", "הֲרֵי", "אֵילּוּ", "יֹאכְלוּ."]

abbrev table1849 (injury later : Bool) := (injury, !(injury && later), true)

theorem textualCase (i l : Bool) :
    ((words.drop 1).take 9 = ["הֶעָרֵל", "וְכָל", "הַטְּמֵאִים", "לֹא", "יֹאכְלוּ", "בַתְּרוּמָה", "נְשֶׁיהֶם", "וְעַבְדֵיהֶם", "יֹאכְלוּ."] ∧
     (words.drop 14).take 6 = ["הֵן", "וְעַבְדֵיהֶן", "יֹאכְלוּ", "וּנְשֵׁיהֶן", "לֹא", "יֹאכְלוּ."]) ∧
    ((table1849 i l).1 ≠ (table1849 i l).2.1 ↔ i = false ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases l <;> decide

theorem consequence (i : Bool) :
    ((words.drop 20).take 11 = ["וְאִם", "לֹא", "יְדָעָהּ", "מִשֶּׁנַּעֲשָׁה", "פְצוּעַ", "דַּכָּא", "וּכְרוּת", "שָׁפְכָה", "הֲרֵי", "אֵילּוּ", "יֹאכְלוּ."]) ∧
    (table1849 i true ≠ table1849 i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ThreeSeatsAtTheTerumahTable
