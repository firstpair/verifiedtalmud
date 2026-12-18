import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PressedFigs
open Catalog
set_option autoImplicit false

def liftable (p : Person) (w m : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ 100≤w ∨ p=«rabbi-yehoshua-b-hananyah» ∧ 100≤m

def attribution11 : List String := ["לִיטְרָא", "קְצִיעוֹת", "שֶׁדְּרָסָהּ", "עַל", "פִּי", "חָבִית", "וְאֵין", "יָדוּעַ", "הֵיכָן", "דְּרָסָהּ.", "עַל", "פִּי", "כַּוֶורֶת", "וְאֵין", "יָדוּעַ", "אֵיכָן", "דְּרָסָהּ.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "אִם", "יֵשׁ", "שָׁם", "מֵאָה", "לִיטְרִין", "יַעֲלֶה", "וְאִם", "לָאו", "לֹא", "תַעֲלֶה.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "אִם", "יֵשׁ", "שָׁם", "מֵאָה", "פוּמִין", "תַּעֲלֶה.", "וְאִם", "לָאו", "הַפּוּמִין", "אֲסוּרִין", "וְהַשּׁוּלַיִים", "מוּתָּרִין", "דִּבְרֵי", "רִבִּי", "יוּדָה.", "רִבִּי", "מֵאִיר", "אָמַר", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "אִם", "יֵשׁ", "שָׁם", "מֵאָה", "פוּמִין", "תַּעֲלֶה", "וְאִם", "לָאו", "הַפּוּמִין", "אֲסוּרִין", "וְהַשּׁוּלַיִים", "מוּתָּרִין.", "רִבִּי", "יוֹשֻׁעַ", "אָמַר", "אֲפִילוּ", "יֵשׁ", "שָׁם", "שְׁלֹשׁ", "מֵאוֹת", "פּוּמִין", "לֹא", "תַעֲלֶה.", "הָדָא", "אָמְרָה", "פּוּמִין", "עָשׂוּ", "אוֹתָן", "כְּדָבָר", "שֶׁדַּרְכּוֹ", "לְהִימָּנוֹת.", "הָדָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן", "דּוּ", "אָמַר", "תַּנָּיִין", "אִינּוּן.", "הָדָא", "מְסַיְיעָא", "לְמָאן", "דְּאָמַר", "דִּבְרֵי", "רִבִּי", "מֵאִיר", "כָּל", "הַדְּבָרִים", "מְקַדְּשִׁין.", "הָדָא", "מְסַיְיעָא", "לְמָאן", "דְּאָמַר", "תַּנָּיִין", "אִינּוּן.", "הָדָא", "אָמְרָה", "דְּלַעַת", "אֲפִילוּ", "אֶחָד", "מִמֵּאָה", "בָהּ", "אוֹסֵר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution11.drop 45).take 3 = ["דִּבְרֵי", "רִבִּי", "יוּדָה."]) else
  if p = «rabbi-meir» then decide ((attribution11.drop 48).take 3 = ["רִבִּי", "מֵאִיר", "אָמַר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution11.drop 87).take 2 = ["לְרִבִּי", "יוֹחָנָן"]) else
  false

theorem contrast (w m : Nat) (k : m≤w) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((¬(liftable «rabbi-eliezer-b-hyrcanus» w m ↔ liftable «rabbi-yehoshua-b-hananyah» w m)) ↔ m<100 ∧ 100≤w) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold liftable at *
  grind

theorem extra (w m d : Nat) (h : liftable «rabbi-eliezer-b-hyrcanus» w m) (k : ¬liftable «rabbi-yehoshua-b-hananyah» w m) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((liftable «rabbi-yehoshua-b-hananyah» (w+d) (m+d) ↔ 100-m≤d) ∧ ¬liftable «rabbi-yehoshua-b-hananyah» (w+d) m) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold liftable at *
  grind

end Talmud.PressedFigs
