import VerifiedTalmud.Catalog
/-! 1:8:4. In the reply to Rabbi Meir, a qualifying death can exempt another party relying on the court without exempting one who lacks such reliance. Keeping the death condition fixed, a positive exemption transfers exactly when the second party can also rely on another. -/
namespace Talmud.MeirRelianceReply
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "הַמְנוּנָא", "כְרִבִּי", "מֵאִיר.", "תַּנֵּי", "תַמָּן.", "הוֹרוּ", "בֵית", "דִּין", "וְעָשׂוּ", "קָהָל.", "מֵת", "אֶחָד", "מִבֵּית", "דִּין", "פְּטוּרִין.", "מֵת", "אֶחָד", "מִן", "הַצִּיבּוּר", "חַיָיבִין.", "אָמַר", "לָהֶן", "רִבִּי", "מֵאִיר.", "אִם", "לַאֲחֵרִים", "הוּא", "פוֹטֵר", "לֹא", "כָל", "שֶׁכֵּן", "עַל", "עַצְמוֹ.", "אָמְרוּ", "לוֹ.", "יִפְטוֹר", "לַאֲחֵרִים", "שֶׁיֵּשׁ", "לָהֶן", "בַּמֶּה", "לִתְלוֹת", "וְאַל", "יִפְטוֹר", "לְעַצְמוֹ", "שֶׁאֵין", "לוֹ", "בַּמֶּה", "לִתְלוֹת."]

def exempt (death reliance : Bool) := death && reliance

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["רִבִּי", "מֵאִיר."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 10 = ["מֵת", "אֶחָד", "מִבֵּית", "דִּין", "פְּטוּרִין.", "מֵת", "אֶחָד", "מִן", "הַצִּיבּוּר", "חַיָיבִין."] ∧
     (words.drop 39).take 13 = ["יִפְטוֹר", "לַאֲחֵרִים", "שֶׁיֵּשׁ", "לָהֶן", "בַּמֶּה", "לִתְלוֹת", "וְאַל", "יִפְטוֹר", "לְעַצְמוֹ", "שֶׁאֵין", "לוֹ", "בַּמֶּה", "לִתְלוֹת."]) ∧
    ((exempt d true = true ∧ exempt d false = false) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 9 = ["אִם", "לַאֲחֵרִים", "הוּא", "פוֹטֵר", "לֹא", "כָל", "שֶׁכֵּן", "עַל", "עַצְמוֹ."] ∧
     (words.drop 41).take 4 = ["שֶׁיֵּשׁ", "לָהֶן", "בַּמֶּה", "לִתְלוֹת"] ∧
     (words.drop 48).take 4 = ["שֶׁאֵין", "לוֹ", "בַּמֶּה", "לִתְלוֹת."]) ∧
    ((exempt true true = true → exempt true r = true) ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MeirRelianceReply
