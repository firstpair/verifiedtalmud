import VerifiedTalmud.Catalog
/-! 1:8:2. Rabbi Eliezer appeals to possible nonfulfillment and Rabbi Yehoshua to an oath made in anger. Either argument can support the common conclusion without both readings being accepted. If at least one reading is accepted, agreement between the two tests requires accepting each of the two readings. The comparison is about textual support only. -/
namespace Talmud.TwoVersesOnReleasingVows
open Catalog

def words : List String := ["הלכה:", "תַּנֵּי.", "רִבִּי", "לִיעֶזֵר", "אוֹמֵר.", "יֵשׁ", "לָהֶן", "עַל", "מַה", "שֶׁיִיסְמְכוּ.", "נִשְׁבַּעְתִּי", "וַאֲקַיְּימָה.", "פְּעָמִים", "שֶׁאֵינוֹ", "מְקַיֵים.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "יֵשׁ", "לָהֶן", "עַל", "מַה", "שֶׁיִיסְמְכוּ.", "אֲשֶׁר", "נִשְׁבַּעְתִּי", "בְאַפִּי.", "בְּאַפִּי", "נִשְׁבַּעְתִּי.", "חוֹזֵר", "אֲנִי", "בִי."]

def basis (p : Person) (unfulfilled anger : Bool) := if p = «rabbi-eliezer-b-hyrcanus» then unfulfilled else anger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רִבִּי", "לִיעֶזֵר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 15).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase (u a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 5 = ["נִשְׁבַּעְתִּי", "וַאֲקַיְּימָה.", "פְּעָמִים", "שֶׁאֵינוֹ", "מְקַיֵים."] ∧
     (words.drop 23).take 8 = ["אֲשֶׁר", "נִשְׁבַּעְתִּי", "בְאַפִּי.", "בְּאַפִּי", "נִשְׁבַּעְתִּי.", "חוֹזֵר", "אֲנִי", "בִי."]) ∧
    ((basis «rabbi-eliezer-b-hyrcanus» u a || basis «rabbi-yehoshua-b-hananyah» u a) = true ↔ u = true ∨ a = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

theorem consequence (u a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 2).take 8 = ["רִבִּי", "לִיעֶזֵר", "אוֹמֵר.", "יֵשׁ", "לָהֶן", "עַל", "מַה", "שֶׁיִיסְמְכוּ."] ∧
     (words.drop 15).take 8 = ["רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "יֵשׁ", "לָהֶן", "עַל", "מַה", "שֶׁיִיסְמְכוּ."]) ∧
    ((u || a) = true → (basis «rabbi-eliezer-b-hyrcanus» u a = basis «rabbi-yehoshua-b-hananyah» u a ↔ u = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases a <;> decide

end Talmud.TwoVersesOnReleasingVows
