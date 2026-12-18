import VerifiedTalmud.Catalog
/-! 3:1:1. Take the stove conditions as already satisfied. The names refer to the schools. Treat the content and return restrictions as two independent tests. Compare returning with leaving in place for the same school and contents. A dish already excluded by the content rule cannot lose eligibility twice. -/
namespace Talmud.TwoDisputesAtTheStove
open Catalog

def words : List String := ["משנה:", "כִּירָה", "שֶׁהִסִּיקוּהָ", "בַקַשׁ", "אוֹ", "בַגְבָבָא", "נוֹתְנִים", "עָלֶיהָ", "תַּבְשִׁיל.", "בַּגֶפֶת", "וּבְעֵצִים", "לֹא", "יִתֵּן", "עַד", "שֶׁיִּגְרוֹף", "אוֹ", "עַד", "שֶׁיִּתֵּן", "אֶת", "הָאֵפֶר.", "בֵּית", "שַׁמַּאי", "אוֹמְרִין", "חַמִּין", "אֲבָל", "לֹא", "תַבְשִׁיל.", "וּבֵית", "הִלֵּל", "אוֹמְרִין", "חַמִּין", "וְתַבְשִׁיל.", "בֵּית", "שַׁמַּאי", "אוֹמְרִין", "נוֹטְלִין", "אֲבָל", "לֹא", "מַחֲזִירִין.", "וּבֵית", "הִלֵּל", "אוֹמְרִין", "אַף", "מַחֲזִירִין:"]

abbrev stove1810 (hillel dish returning : Bool) := (hillel || !dish) && (hillel || !returning)

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 20).take 2 = ["בֵּית", "שַׁמַּאי"]) else
  if p = «hillel» then decide ((words.drop 27).take 2 = ["וּבֵית", "הִלֵּל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 20).take 7 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִין", "חַמִּין", "אֲבָל", "לֹא", "תַבְשִׁיל."] ∧
     (words.drop 27).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִין", "חַמִּין", "וְתַבְשִׁיל."]) ∧
    (stove1810 false d false = stove1810 true d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 32).take 7 = ["בֵּית", "שַׁמַּאי", "אוֹמְרִין", "נוֹטְלִין", "אֲבָל", "לֹא", "מַחֲזִירִין."] ∧
     (words.drop 39).take 5 = ["וּבֵית", "הִלֵּל", "אוֹמְרִין", "אַף", "מַחֲזִירִין:"]) ∧
    (stove1810 h d false ≠ stove1810 h d true ↔ h = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.TwoDisputesAtTheStove
