import VerifiedTalmud.Catalog
/-! 4:5:5. Restrict Rabbi Shimon’s formulation to a two-item universe. Test the closure of an initial pair of permissions rather than generalizing beyond this discussion. After one application both coordinates agree, for every starting pair. -/
namespace Talmud.ShimonPermissionExtension
open Catalog

def words : List String := ["אֵין", "מַקִּיפִין", "שְׁתֵּי", "חָבִיּוֹת", "לִשְׁפּוֹת", "עֲלֵיהֶן", "אֶת", "הַקְּדֵירָה.", "מִשֵּׁם", "בּוֹנֶה.", "תַּנֵּי.", "לֹא", "יֵצֵא", "סוּמֵא", "בְמַקְלוֹ", "וְלֹא", "רוֹעֶה", "בְתַרְמִילוֹ.", "וְרִבִּי", "שִׁמְעוֹן", "מַתִּיר.", "וְכֵן", "הָיָה", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "הוֹאִיל", "וְהוּא", "מוּתָּר", "בְּדָבָר", "אֶחָד.", "יְהֵא", "מוּתָּר", "בְּכָל", "הַדְּבָרִים."]

abbrev extend (first second : Bool) := (first || second, first || second)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 1 = ["שִׁמְעוֹן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 5 = ["הוֹאִיל", "וְהוּא", "מוּתָּר", "בְּדָבָר", "אֶחָד."] ∧
     (words.drop 31).take 4 = ["יְהֵא", "מוּתָּר", "בְּכָל", "הַדְּבָרִים."]) ∧
    (extend a b ≠ (a,b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 3 = ["וְרִבִּי", "שִׁמְעוֹן", "מַתִּיר."]) ∧
    (extend (extend a b).1 (extend a b).2 = extend a b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShimonPermissionExtension
