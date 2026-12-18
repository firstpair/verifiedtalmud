import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FieldAnalogy
open Catalog
set_option autoImplicit false

def field (p : Person) (c w : Prop) := (p=«rabbi-yose-b-chalafta» ∧ c ∧ ¬w) ∨ (p=«shimon-bar-yochai» ∧ w)

def attribution9 : List String := ["רִבִּי", "יוּדָה", "אוֹמֶר.", "גֵּר", "תּוֹשָׁב", "בְּשַׁבָּת", "כְּיִשְׂרָאֵל", "בְּיוֹם", "טוֹב.", "מַה", "יִשְׂרָאֵל", "בְּיוֹם", "טוֹב", "אוֹפֶה", "וּמְבַשֵּׁל", "וְאָסוּר", "בְּכָל", "מְלָאכָה", "אַף", "גֵּר", "תּוֹשָׁב", "בְּשַׁבָּת", "כֵּן.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "גֵּר", "תּוֹשָׁב", "בְּשַׁבָּת", "כְּיִשְׂרָאֵל", "בְּחוֹלוֹ", "שֶׁלְּמוֹעֵד.", "מַה", "יִשְׂרָאֵל", "בְּחוֹלוֹ", "שֶּׁל", "מוֹעֵד", "מְגַבֵּב", "מֵעַל", "פְּנֵי", "הַשָּׂדֶה", "וְאָסוּר", "בְּכָל", "מְלֶאכֶת", "הַשָּׂדֶה", "אַף", "גֵּר", "תּוֹשָׁב", "בְּשַׁבָּת", "כֵּן.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֶר.", "גֵּר", "תּוֹשָׁב", "בְּשַׁבָּת", "כְּיִשְׂרָאֵל", "בִּשְׁאָר", "יְמוֹת", "הַשָּׁנָה.", "מַה", "יִשְׂרָאֵל", "בִּשְׁאָר", "יְמוֹת", "הַשָּׁנָה", "חוֹרֵשׁ", "וְזוֹרֵעַ", "וְקוֹצֵר", "אַף", "גֵּר", "תּוֹשָׁב", "בְּשַׁבָּת", "כֵּן.", "רַב", "אָדָא", "רַב", "הַמְנוּנָא", "רַב", "אָדָא", "בַּר", "אַחֲוָוא", "בְשֵׁם", "רַב.", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution9.drop 0).take 2 = ["רִבִּי", "יוּדָה"]) else
  if p = «adda-resident-sabbath» then decide ((attribution9.drop 73).take 4 = ["רַב", "אָדָא", "רַב", "הַמְנוּנָא"]) else
  if p = «hamnuna-resident-sabbath» then decide ((attribution9.drop 75).take 2 = ["רַב", "הַמְנוּנָא"]) else
  if p = «rav-adda-b-achvah» then decide ((attribution9.drop 77).take 4 = ["רַב", "אָדָא", "בַּר", "אַחֲוָוא"]) else
  if p = «rav» then decide ((attribution9.drop 81).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem separate (c w : Prop) (x : field «rabbi-yose-b-chalafta» c w ∨ field «shimon-bar-yochai» c w) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «adda-resident-sabbath» = true ∧
     participant «hamnuna-resident-sabbath» = true ∧
     participant «rav-adda-b-achvah» = true ∧
     participant «rav» = true) ∧
    ((field «shimon-bar-yochai» c w ↔ w) ∧ (field «rabbi-yose-b-chalafta» c w ↔ ¬w)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» := by decide
  unfold field at *
  grind

theorem partialInfo (c : Prop) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «adda-resident-sabbath» = true ∧
     participant «hamnuna-resident-sabbath» = true ∧
     participant «rav-adda-b-achvah» = true ∧
     participant «rav» = true) ∧
    ((field «rabbi-yose-b-chalafta» c False ∧ field «shimon-bar-yochai» c True) ↔ c) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» := by decide
  unfold field at *
  grind

end Talmud.FieldAnalogy
