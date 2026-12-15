import VerifiedTalmud.Catalog
/-! 2:3:3. He validates a marriage done elsewhere unless the agent was told “only at place X”, and he agrees that “she is at place X” merely indicates where she is. The flags mark Rebbi Eleazar’s view, a mere indication of place, and marriage at the named place. Which Rebbi Eleazar this is the passage does not settle, so he is left unnamed. The rabbis of the mishna void a marriage done elsewhere after an instruction naming a place, but agree that “she is at place X” only indicates a place. -/
namespace Talmud.OnlyIndicatingAPlace
open Catalog

def words : List String := ["הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת.", "אוֹף", "רִבִּי", "לָעְזָר", "מוֹדֶה", "בָהּ.", "שֶׁאֵינוֹ", "אֶלֵּא", "כְמַרְאֶה", "לָהּ", "מָקוֹם.", "אוֹף", "רַבָּנִין", "מוֹדֵיי", "בָהּ.", "שֶׁאֵינוֹ", "אֶלֵּא", "כְמַרְאֶה", "לָהּ", "מָקוֹם."]

abbrev married (eleazarView mereIndication matched : Bool) : Bool := mereIndication || matched || eleazarView

theorem textualCase (m : Bool) :
    ((words.drop 3).take 5 = ["אוֹף", "רִבִּי", "לָעְזָר", "מוֹדֶה", "בָהּ."]) ∧
    (married true true m = true ∧ married true false false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    ((words.drop 13).take 4 = ["אוֹף", "רַבָּנִין", "מוֹדֵיי", "בָהּ."]) ∧
    (married false true m = true ∧ married false false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OnlyIndicatingAPlace
