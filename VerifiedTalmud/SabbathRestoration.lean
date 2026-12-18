import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SabbathRestoration
open Catalog
set_option autoImplicit false

def returnDay (p : Person) (d : Nat) (h s : Prop) := p=«shimon-bar-yochai» ∧ (1≤d ∧ (h ↔ 2≤d) ∧ (s ↔ 3≤d))

def attribution10 : List String := ["אָבֵל", "בַּשַּׁבָּת", "הָרִאשׁוֹנָה", "אֵינוֹ", "הוֹלֵךְ", "לְבֵית", "הַכְּנֶסֶת.", "בַּשְּׁנִיָיה", "הוֹלֵךְ", "לְבֵית", "הַכְּנֶסֶת", "וְאֵינוֹ", "יוֹשֵׁב", "בִּמְקוֹמוֹ.", "בַּשְּׁלִישִּׁית", "יוֹשֵׁב", "בִּמְקוֹמוֹ", "וְאֵינוֹ", "מְדַבֵּר.", "בָּרְבִיעִית", "שׁוֹוֶה", "לְכָל", "אָדָם.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "אֵיפְשַׁר", "לוֹמַר", "בַּשַּׁבָּת", "הָרִאשׁוֹנָה", "שֶׁהָרַבִּים", "מִתְעַסְּקִין", "עִמּוֹ.", "אֶלָּא", "הַשְּׁנִיָיה", "הִיא", "הָרִאשׁוֹנָה.", "הַשְּׁלִישִּׁית", "הִיא", "הַשְּׁנִיָיה.", "הָרְבִיעִית", "הִיא", "הַשְּׁלִישִּׁית.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אָבֵל", "בַּשַּׁבָּת", "הָרִאשׁוֹנָה", "הוֹלֵךְ", "לְבֵית", "הַכְּנֶסֶת", "וְאֵינוֹ", "יוֹשֵׁב", "בִּמְקוֹמוֹ.", "בַּשְּׁנִיָיה", "יוֹשֵׁב", "בִּמְקוֹמוֹ", "וְאֵינוֹ", "מְדַבֵּר.", "בַּשְּׁלִישִּׁית", "שׁוֶֹה", "לְכָל", "אָדָם.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "הֲלָכָה", "כְדִבְרֵי", "מִי", "שֶׁהוּא", "מוֹסִיף", "יָמִים."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution10.drop 23).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution10.drop 64).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem interval (d : Nat) (h s : Prop) (x : returnDay «shimon-bar-yochai» d h s) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((h ∧ ¬s ↔ d=2) ∧ (s → h)) := by
  refine ⟨by decide, ?_⟩
  unfold returnDay at *
  grind

theorem lag (d : Nat) (h s a b : Prop) (x : returnDay «shimon-bar-yochai» d h s) (y : returnDay «shimon-bar-yochai» (d+1) a b) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((h ↔ b) ∧ a ∧ (¬s → d≤2)) := by
  refine ⟨by decide, ?_⟩
  unfold returnDay at *
  grind

end Talmud.SabbathRestoration
