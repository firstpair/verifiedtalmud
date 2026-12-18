import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WageRelease
open Catalog
set_option autoImplicit false

def earlier (p : Person) (i n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (1≤i ∧ i<n)

def attribution1 : List String := ["משנה:", "הַשְׁבִיעִית", "מְשַׁמֶּטֶת", "אֶת", "הַמִּלְוָה", "בִשְׁטָר", "וְשֶׁלֹּא", "בִשְׁטָר.", "הַקָּפַת", "הֶחָנוּת", "אֵינָהּ", "מְשַׁמֶּטֶת.", "אִם", "עֲשָׂאָהּ", "מִלְוָה", "הֲרֵי", "זוֹ", "מְשַׁמֶּטֶת.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "הָרִאשׁוֹן", "הָרִאשׁוֹן", "מְשַׁמֵּיט.", "שְׂכַר", "שָׂכִיר", "אֵינוֹ", "מְשַׁמֵּט", "וְאִם", "עֲשָׂאוֹ", "מִלְוָה", "הֲרֵי", "זוֹ", "מְשַׁמֵּיט.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "כָּל", "מְלָאכָה", "שֶׁהִיא", "פּוֹסֶקֶת", "בַּשְּׁבִיעִית", "מְשַׁמֶּטֶת", "אֵינָהּ", "פּוֹסֶקֶת", "בַּשְּׁבִיעִית", "אֵינָהּ", "מְשַׁמֶּטֶת.", "הַשּׁוֹחֵט", "אֶת", "הַפָּרָה", "וְחִילְּקָהּ", "בְּרֹאשׁ", "הַשָּׁנָה", "אִם", "הָיָה", "הַחוֹדֶשׁ", "מְעוּבָּר", "מְשַׁמֵּיט", "וְאִם", "לָאו", "אֵינוֹ", "מְשַׁמֵּיט.", "הָאוֹנֵס", "וְהַמְּפַתֶּה", "וְהַמּוֹצִיא", "שֵׁם", "רַע", "וְכָל", "מַעֲשֵֹה", "בֵית", "דִּין", "אֵינָן", "מַשְׁמִיטִין.", "הַמַּלְוֶה", "עַל", "הַמַּשְׁכּוֹן", "וְהַמּוֹסֵר", "שְׁטָרוֹתָיו", "לְבֵית", "דִּין", "אֵין", "מַשְׁמִיטִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution1.drop 34).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem increment (i n : Nat) : (participant «rabbi-yose-b-chalafta» = true) ∧
    ((earlier «rabbi-yehudah-b-ilai» i (n+1) ∧ ¬earlier «rabbi-yehudah-b-ilai» i n) ↔ i=n ∧ 0<n) := by
  refine ⟨by decide, ?_⟩
  unfold earlier at *
  grind

theorem extension (i n k : Nat) (h : earlier «rabbi-yehudah-b-ilai» i n) : (participant «rabbi-yose-b-chalafta» = true) ∧
    (earlier «rabbi-yehudah-b-ilai» i (n+k) ∧ i+1≤n ∧ ¬earlier «rabbi-yehudah-b-ilai» n n) := by
  refine ⟨by decide, ?_⟩
  unfold earlier at *
  grind

end Talmud.WageRelease
