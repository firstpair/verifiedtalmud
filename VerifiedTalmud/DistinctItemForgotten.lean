import VerifiedTalmud.Catalog
/-! 6:2:2–3. The flag marks a distinctive item or place. The flag records whether the item beside the attached landmark is itself attached. The cases differ exactly on this point. -/
namespace Talmud.DistinctItemForgotten
open Catalog

def paragraph2 : List String := ["הלכה:", "וְקַשְׁיָא", "עַל", "דְּבֵית", "שַׁמַּאי", "בְּגָפָה", "וּבְגָדִישׁ", "דָּבָר", "שֶׁהוּא", "מְסוּיָים", "וְאִינּוּן", "אָמְרֵי", "אֵינָן", "שִׁכְחָה.", "וְקַשְׁיָא", "עַל", "דְּבֵית", "הִלֵּל", "בְּבָקָר", "וְּבְכֵלִים", "דָּבָר", "שֶׁאֵינוֹ", "מְסוּיָים", "וְאִינּוּן", "אָמְרִין", "הוּא", "שִׁכְחָה."]
def paragraph3 : List String := ["בִּמְקוֹמוֹ", "הוּא", "עוֹמֵד", "בְּצַד", "הַגַּת", "אוֹ", "בְצַד", "פִּירְצָה", "מַתְנִיתָא", "דְּבֵית", "שַׁמַּאי", "דְּבֵית", "שַׁמַּאי", "אָמְרִין", "אֵינוֹ", "שִׁכְחָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "דִּבְרֵי", "הַכֹּל", "הִיא.", "תַּמָּן", "דָּבָר", "מְחוּבָּר", "בְּצַד", "דָּבָר", "מְחוּבָּר", "בְּרַם", "הָכָא", "דָבָר", "תָּלוּשׁ", "בְּצַד", "דָּבָר", "מְחוּבָּר."]

def words : List String := paragraph2 ++ paragraph3
abbrev shammaiForgotten (distinct : Bool) := !distinct
abbrev expected (attached : Bool) := attached

theorem textualCase (d : Bool) :
    ((words.drop 7).take 7 = ["דָּבָר", "שֶׁהוּא", "מְסוּיָים", "וְאִינּוּן", "אָמְרֵי", "אֵינָן", "שִׁכְחָה."]) ∧
    (shammaiForgotten d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 49).take 13 = ["תַּמָּן", "דָּבָר", "מְחוּבָּר", "בְּצַד", "דָּבָר", "מְחוּבָּר", "בְּרַם", "הָכָא", "דָבָר", "תָּלוּשׁ", "בְּצַד", "דָּבָר", "מְחוּבָּר."]) ∧
    (expected a ≠ expected b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DistinctItemForgotten
