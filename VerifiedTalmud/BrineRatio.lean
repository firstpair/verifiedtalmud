import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BrineRatio
open Catalog
set_option autoImplicit false

def ratio (p : Person) (q n : Nat) := p=«rabbi-abahu» ∧ (0<q ∧ n=2*24*4*q)

def attribution4 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה", "רוֹבַע", "צִיר", "בִּסְאָתַיִם", "צִיר.", "וַהֲלֹא", "אֵין", "צִיר", "דָּג", "טָמֵא", "[מַצִּיל].", "אָמַר", "רִבִּי", "אַבָּהוּ", "חָשְׁבִית", "יָתָהּ", "קָרוֹב", "לְמָאתַיִם.", "רִבִּי", "אִילָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בַּר", "חִיָיה", "רוֹבַע", "צִיר", "בִּסְאָתַיִם", "דָּגִים", "וְצִיר.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יֹאשַׁיָּה", "וְהוֹרֵי", "כֵן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((attribution4.drop 3).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution4.drop 24).take 2 = ["רִבִּי", "אִילָא"]) else
  if p = «simeon-b-hiyya» then decide ((attribution4.drop 27).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yoshiah» then decide ((attribution4.drop 39).take 2 = ["רִבִּי", "יֹאשַׁיָּה"]) else
  false

theorem estimate (q n : Nat) (x : ratio «rabbi-abahu» q n) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «simeon-b-hiyya» = true ∧
     participant «rabbi-yoshiah» = true) ∧
    (n=192*q ∧ n<200*q ∧ 200*q-n=8*q) := by
  refine ⟨by decide, ?_⟩
  unfold ratio at *
  grind

theorem supplement (q n z : Nat) (h : ratio «rabbi-abahu» q n) : (participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «simeon-b-hiyya» = true ∧
     participant «rabbi-yoshiah» = true) ∧
    ((200*q≤n+z ↔ 8*q≤z) ∧ ¬(200*q≤n+q)) := by
  refine ⟨by decide, ?_⟩
  unfold ratio at *
  grind

end Talmud.BrineRatio
