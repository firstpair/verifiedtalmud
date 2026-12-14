import VerifiedTalmud.Catalog
/-! 7:4:6. Rights are numbered: 0 inheriting her, 1 her finds, 2 her earnings, 3 annulling her vows. While he lives she is his wife, so he inherits her. Jerusalem Rebbi Eleazar (לעזר) is taken as rabbi-elazar-b-pedat and Rebbi Ze‘ira as rav-zera. She is a married woman in every respect, so all four rights hold; a fifth, unrelated right is not claimed. -/
namespace Talmud.MarriedInAllRespectsForInheritance
open Catalog

def words : List String := ["לְיֵי", "דָא", "מִילָּה.", "רִבִּי", "לָעְזָר", "אוֹמֵר.", "לְיוֹרְשָׁהּ.", "דְּתַנִינָן", "תַּמָּן.", "וְזַכַּאי", "בִּמְצִיאָתָהּ", "וּבְמַעֲשֵׂה", "יָדֶיהָ", "וּבְהֵפֵר", "נְדָרֶיהָ.", "אָמַר", "רִבִּי", "זְעִירָא.", "זֹאת", "אוֹמֶרֶת", "שֶׁהִיא", "כְאֵשֶׁת", "אִישׁ", "לְכָל", "דָּבָר."]

abbrev husbandRight (marriedInAllRespects : Bool) (right : Nat) : Bool := marriedInAllRespects && right < 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 3 = ["רִבִּי", "לָעְזָר", "אוֹמֵר."]) else
  if p = «rav-zera» then decide ((words.drop 15).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 3).take 4 = ["רִבִּי", "לָעְזָר", "אוֹמֵר.", "לְיוֹרְשָׁהּ."]) ∧
    (husbandRight true 0 = true ∧ husbandRight false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 18).take 7 = ["זֹאת", "אוֹמֶרֶת", "שֶׁהִיא", "כְאֵשֶׁת", "אִישׁ", "לְכָל", "דָּבָר."]) ∧
    (husbandRight true 3 = true ∧ husbandRight true 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarriedInAllRespectsForInheritance
