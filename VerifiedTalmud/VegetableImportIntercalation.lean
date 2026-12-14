import VerifiedTalmud.Catalog
/-! 1:2:23. A true flag means Rabbi’s permission to import vegetables is already in force. After the permission the seventh year is like the other years of the cycle for this purpose. -/
namespace Talmud.VegetableImportIntercalation
open Catalog

def words : List String := ["אֵין", "מְעַבְּרִין", "לֹא", "בַשְּׁבִיעִית", "וְלֹא", "בְמוֹצָאֵי", "שְׁבִיעִית.", "וְאִם", "עִיבְּרוּהָ", "הֲרֵי", "זוֹ", "מְעוּבֶּרֶת.", "אֵימָתַי", "רְגִילִין", "לְעַבֵּר.", "בְּעַרְבֵי", "שְׁבִיעִיּוֹת.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "הָדָא", "דְתֵימַר", "עַד", "שֶׁלֹּא", "הִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מֵחוּץ", "לָאָרֶץ", "לָאָרֶץ.", "אֲבָל", "מִשֶּׁהִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מִחוּצָה", "לָאָרֶץ", "לָאָרֶץ", "הִיא", "שְׁבִיעִית", "הִיא", "שְׁאָר", "שְׁנֵי", "שָׁבוּעַ."]

abbrev restricted (permitted : Bool) := !permitted

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 18).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 21).take 1 = ["אַבָּהוּ."]) else
  if p = «rabi» then decide ((words.drop 26).take 2 = ["הִתִּיר", "רִבִּי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 24).take 9 = ["עַד", "שֶׁלֹּא", "הִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מֵחוּץ", "לָאָרֶץ", "לָאָרֶץ."]) ∧
    (restricted p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 41).take 6 = ["הִיא", "שְׁבִיעִית", "הִיא", "שְׁאָר", "שְׁנֵי", "שָׁבוּעַ."]) ∧
    (restricted true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VegetableImportIntercalation
