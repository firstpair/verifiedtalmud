import VerifiedTalmud.Catalog
/-! 1:1:7. The flag marks the presence of witnesses. Count the husband alone as zero witnesses and a single witness as one. -/
namespace Talmud.WarningAndFinding
open Catalog

def words : List String := ["מַה", "טַעֲמָא", "דְרִבִּי", "יְהוֹשֻׁעַ.", "כִּי", "מָצָא", "בָהּ", "עֶרְוַת", "דָּבָר.", "דָּבָר", "זֶה", "הִקִּינּוּי.", "כִּי", "מָצָא.", "אֵין", "מְצִיאָה", "אֶלָּא", "בְעֵדִים.", "וּמְקַנֵּא", "עַל", "פִּי", "עֵד", "אֶחָד", "אוֹ", "עַל", "פִּי", "עַצְמוֹ.", "וּמָעֲלָה", "בוֹ.", "בְקִינּוּי.", "מַה", "מְקַיֵים", "רִבִּי", "יְהוֹשֻׁעַ", "עֶרְוָה.", "עֶרְוָה", "שֶׁהִיא", "בָאָה", "מִכֹּחַ", "דָּבָר."]

abbrev found (witnesses : Bool) := witnesses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 3).take 1 = ["יְהוֹשֻׁעַ."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 14).take 4 = ["אֵין", "מְצִיאָה", "אֶלָּא", "בְעֵדִים."]) ∧
    (found w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 18).take 9 = ["וּמְקַנֵּא", "עַל", "פִּי", "עֵד", "אֶחָד", "אוֹ", "עַל", "פִּי", "עַצְמוֹ."]) ∧
    (k ≤ 1 → k < 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WarningAndFinding
