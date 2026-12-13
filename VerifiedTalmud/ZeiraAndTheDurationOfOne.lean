import VerifiedTalmud.Catalog
/-! 2:1:7. Count distinct acknowledgments in the instruction, one each for heaven and earth and four for the directions. The model gives a minimum of six references, with no numerical claim about time or breath. A budget for individual references permits the stated coverage exactly when at least six slots are available. A larger budget by itself does not specify how to use them. -/
namespace Talmud.ZeiraAndTheDurationOfOne
open Catalog

def words : List String := ["תַּנִּי", "צָרִיךְ", "לְהַאֲרִיךְ", "בְּאֶחָד.", "רַב", "נַחְמָן", "בַּר", "יַעֲקֹב", "אָמַר", "וּבִלְבַד", "בְּד׳.", "סוּמֲכוֹס", "בַּר", "יוֹסֵף", "אוֹמֵר", "כָּל", "הַמַּאֲרִיךְ", "בְּאֶחָד", "מַאֲרִיכִין", "לוֹ", "יָמָיו", "וּשְׁנוֹתָיו", "בְּטוֹבָה.", "רִבִּי", "יִרְמְיָה", "הֲוָה", "מַאֲרִיךְ", "סַגִּין.", "אָמַר", "לֵיהּ", "רִבִּי", "זְעִירָא", "לֵית", "אַתְּ", "צָרִיךְ", "כָּל", "הָכִין", "אֶלָּא", "כְדֵי", "שֶׁתַּמְלִיכֵהוּ", "בַשָּׁמַיִם", "וּבָאָרֶץ", "וּבְאַרְבַּע", "רוּחוֹת", "הָעוֹלָם."]

def complete (heaven earth directions : Nat) := 1 ≤ heaven ∧ 1 ≤ earth ∧ 4 ≤ directions

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 4 = ["רַב", "נַחְמָן", "בַּר", "יַעֲקֹב"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 23).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 30).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 23).take 5 = ["רִבִּי", "יִרְמְיָה", "הֲוָה", "מַאֲרִיךְ", "סַגִּין."] ∧
     (words.drop 40).take 5 = ["בַשָּׁמַיִם", "וּבָאָרֶץ", "וּבְאַרְבַּע", "רוּחוֹת", "הָעוֹלָם."]) ∧
    (complete a b c → 6 ≤ a+b+c ∧ (a+b+c = 6 ↔ a = 1 ∧ b = 1 ∧ c = 4)) := by
  refine ⟨by decide, ?_⟩
  unfold complete
  omega

theorem consequence (t : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 32).take 5 = ["לֵית", "אַתְּ", "צָרִיךְ", "כָּל", "הָכִין"] ∧
     (words.drop 37).take 3 = ["אֶלָּא", "כְדֵי", "שֶׁתַּמְלִיכֵהוּ"]) ∧
    ((∃ a b c, a+b+c = t ∧ complete a b c) ↔ 6 ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold complete
  constructor
  · rintro ⟨a,b,c,h,j⟩; omega
  · intro h; exact ⟨1,1,t-2,by omega,by omega⟩

end Talmud.ZeiraAndTheDurationOfOne
