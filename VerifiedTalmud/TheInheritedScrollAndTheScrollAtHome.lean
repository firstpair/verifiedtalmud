import VerifiedTalmud.Catalog
/-! 3:6:4. The negative statement concerns selling the father’s Torah scroll. For a sale, the specified family relationship distinguishes the case from the sale of some other scroll. This models the premise alone. Suppose the sold scroll leaves the house. The wording about keeping a scroll does not specify its provenance. The household can still meet that description by keeping a different scroll. No inference about actual prosperity follows. -/
namespace Talmud.TheInheritedScrollAndTheScrollAtHome
open Catalog

def words : List String := ["תַּנֵּי.", "הַמּוֹכֵר", "סֵפֶר", "תּוֹרָה", "שֶׁלְאָבִיו", "אֵינוֹ", "רוֹאֶה", "סֵימַן", "בְּרָכָה", "לְעוֹלָם.", "וְכָל", "הַמְּקַיֵים", "סֵפֶר", "תּוֹרָה", "בְּתוֹךְ", "בֵּיתוֹ", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "הוֹן", "וְעוֹשֶׁר", "בְּבֵיתוֹ", "וְצִדְקָתוֹ", "עוֹמֶדֶת", "לָעַד."]

abbrev sale1024 (inherited sold : Bool) := inherited && sold
abbrev household1024 (keptSame keptAnother : Bool) := keptSame || keptAnother

theorem textualCase (i : Bool) :
    ((words.drop 1).take 9 = ["הַמּוֹכֵר", "סֵפֶר", "תּוֹרָה", "שֶׁלְאָבִיו", "אֵינוֹ", "רוֹאֶה", "סֵימַן", "בְּרָכָה", "לְעוֹלָם."]) ∧
    (sale1024 i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s a : Bool) :
    ((words.drop 10).take 6 = ["וְכָל", "הַמְּקַיֵים", "סֵפֶר", "תּוֹרָה", "בְּתוֹךְ", "בֵּיתוֹ"] ∧
     (words.drop 22).take 3 = ["וְצִדְקָתוֹ", "עוֹמֶדֶת", "לָעַד."]) ∧
    (sale1024 true s = true ∧ household1024 (!s) a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.TheInheritedScrollAndTheScrollAtHome
