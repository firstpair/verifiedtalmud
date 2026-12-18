import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HeapCapacity
open Catalog
set_option autoImplicit false

def heap (p : Person) (h x q : Nat) := p=«shimon-bar-yochai» ∧ (q=30+10*h+x)

def attribution1 : List String := ["משנה:", "מֵאֵימָתַי", "מוֹצִיאִין", "זְבָלִים", "לָאַשְׁפָּתוֹת", "מִשֶּׁיִּפְסְקוּ", "עוֹבְדֵי", "עֲבוֹדָה", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מִשֶּׁיָּבַשׁ", "הַמָּתוֹק.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "מִשֶּׁיִּקָּשֵׁר.", "עַד", "כַּמָּה", "מְזַבְּלִים", "עַד", "שָׁלֹשׁ", "שָׁלֹשׁ", "אַשְׁפָּתוֹת", "לְבֵית", "סְאָה", "שֶׁל", "עֶשֶׂר", "עֶשֶׂר", "מַשְׁפֵּלוֹת", "וְשֶׁל", "לֶתֶךְ", "לֶתֶךְ.", "מוֹסִיפִין", "עִל", "הַמַּשְׁפֵּלוֹת", "וְאֵין", "מוֹסִיפִין", "עִל", "הָאַשְׁפָּתוֹת", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "אַף", "עַל", "הָאַשְׁפָּתוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution1.drop 8).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution1.drop 11).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution1.drop 16).take 3 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר"]) else
  false

theorem replaceHeaps (h x q : Nat) (y : heap «shimon-bar-yochai» h x q) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (heap «shimon-bar-yochai» 0 (10*h+x) q ∧ (q>30 ↔ h>0 ∨ x>0)) := by
  refine ⟨by decide, ?_⟩
  unfold heap at *
  grind

theorem bound (h x q : Nat) (y : heap «shimon-bar-yochai» h x q) (r : x<10) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true) ∧
    (10*h≤q-30 ∧ q-30<10*(h+1)) := by
  refine ⟨by decide, ?_⟩
  unfold heap at *
  grind

end Talmud.HeapCapacity
