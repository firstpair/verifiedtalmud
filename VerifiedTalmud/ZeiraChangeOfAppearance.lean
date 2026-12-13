import VerifiedTalmud.Catalog
/-! 1:6:3. In the model of Shmuel’s two stated grounds, Rabbi Zeira’s exception changes the outcome exactly when a change attributable to intercourse is the sole ground. With the exception for a change of appearance applied, the distinct cessation and recurrence condition alone determines the two-ground test. -/
namespace Talmud.ZeiraChangeOfAppearance
open Catalog

def words : List String := ["שְׁמוּאֵל", "אָמַר.", "לַיְלָה", "וְיוֹם", "עוֹנָה.", "וּמִקְצַת", "עוֹנָה", "כְּכוּלָּהּ.", "הִפְסִיקָה", "וְאַחַר", "כָּךְ", "רָאָת", "טְמֵיאָה.", "שִׁינָּת", "מַרְאֵה", "דָמֶיהָ", "טְמֵיאָה.", "אָמַר", "רִבִּי", "זְעִירָה.", "בְּשֶׁלֹּא", "שִׁינָּת", "מַחֲמַת", "הַתַּשְׁמִישׁ.", "אֲבָל", "אִם", "שִׁינָּת", "מַחֲמַת", "הַתַּשְׁמִישׁ", "טְהוֹרָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וּמַתְנִיתָא", "אָמְרָה", "כֵן.", "וּבְתוּלָה", "שֶׁדָּמֶיהָ", "טְהוֹרִין.", "הָדָא", "אָמְרָה.", "שִׁינָּת", "מַחֲמַת", "תַּשְׁמִישׁ", "טְהוֹרָה.", "וְאִם", "אוֹמֵר", "אַתְּ.", "שִׁינָּת", "מַחֲמַת", "הַתַּשְׁמִישׁ", "תְּהֵא", "טְמֵאָה.", "וּתְשַׁמֵּשׁ", "בְּעִד.", "שֶׁמָּא", "תְשַׁנֶּה", "מַחֲמַת", "הַתַּשְׁמִישׁ", "וּתְהֵא", "טְמֵיאָה."]

def initial (stopped changed : Bool) := stopped || changed
def qualified (stopped changed caused : Bool) := stopped || (changed && !caused)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 18).take 2 = ["רִבִּי", "זְעִירָה."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  false

theorem textualCase (s c x : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 9 = ["הִפְסִיקָה", "וְאַחַר", "כָּךְ", "רָאָת", "טְמֵיאָה.", "שִׁינָּת", "מַרְאֵה", "דָמֶיהָ", "טְמֵיאָה."] ∧
     (words.drop 20).take 4 = ["בְּשֶׁלֹּא", "שִׁינָּת", "מַחֲמַת", "הַתַּשְׁמִישׁ."]) ∧
    (initial s c ≠ qualified s c x ↔ c = true ∧ x = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 6 = ["אֲבָל", "אִם", "שִׁינָּת", "מַחֲמַת", "הַתַּשְׁמִישׁ", "טְהוֹרָה."] ∧
     (words.drop 41).take 4 = ["שִׁינָּת", "מַחֲמַת", "תַּשְׁמִישׁ", "טְהוֹרָה."]) ∧
    (qualified s true true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ZeiraChangeOfAppearance
