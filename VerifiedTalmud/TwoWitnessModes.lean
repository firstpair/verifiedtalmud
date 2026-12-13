import VerifiedTalmud.Catalog
/-! 4:5:2. Alternative ways of grounding testimony for the claims under discussion. -/
namespace Talmud.TwoWitnessModes
open Catalog

def words : List String := ["הלכה:", "מַשְׁבִּיעַ", "אֲנִי", "עֲלֵיכֶם", "כול׳.", "תַּנֵּי.", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "אוֹמֵר.", "מַה", "תַלְמוּד", "לוֹמַר", "וְהוּא", "עֵד", "אוֹ", "רָאָה", "אוֹ", "יָדָע", "וגו׳.", "לֹא", "אָמַרְתִּי", "אֶלָּא", "בְעֵדוּת", "שֶׁאֶיפְשָׁר", "לְהִתְקַיֵים", "בִּידִיעָה", "וְשֶׁלֹּא", "בִרְאִיָיה.", "בִּרְאִיָיה", "וְשֶׁלֹּא", "בִידִיעָה."]

def modes (p : Person) := if p = «rabbi-yose-hagelili» then [(true,false),(false,true)] else []
theorem text : modes «rabbi-yose-hagelili» = [(true,false),(false,true)] ∧ words[15]? = words[17]? ∧
    words[27]? = words[30]? ∧ words[27]? = some "וְשֶׁלֹּא" := by decide
theorem boundary (knows saw : Bool) : (knows,saw) ∈ modes «rabbi-yose-hagelili» ↔ knows ≠ saw := by
  cases knows <;> cases saw <;> decide
theorem exchange (x y : Bool) : (x,y) ∈ modes «rabbi-yose-hagelili» ↔ (y,x) ∈ modes «rabbi-yose-hagelili» := by
  rw [boundary,boundary,ne_comm]

end Talmud.TwoWitnessModes
