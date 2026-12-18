import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BonusAllocation
open Catalog
set_option autoImplicit false

def bonus (p : Person) (a b v : Nat) := p=«rabbi-yose-b-chalafta» ∧ (a=b ∧ a+b=v)

def attribution6 : List String := ["מַתְנִיתִין", "דְּרִבִּי", "יוֹסֵי", "דְּתַנִּי", "הַלּוֹקֵחַ", "סְתָם", "צָרִיךְ", "לְעַשֵּׂר.", "מַה", "נָן", "קַיָימִין.", "אִם", "בְּשֶׁאָמַר", "לוֹ", "צֵא", "וּלְקַח", "לִי", "שְׁלוּחוֹ", "הוּא.", "צֵא", "וּלְקַח", "לָךְ", "שֶׁלּוֹ", "הֵן.", "אֶלָּא", "כִּי", "נָן", "קַיָימִין", "בִּסְתָם", "רִבִּי", "יוּדָה", "אוֹמֵר", "לֹא", "נִתְכַּוֵון", "הַמּוֹכֵר", "לְזַכּוֹת", "אֶלָּא", "לַלּוֹקֵחַ.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "לֹא", "נִתְכַּוֵון", "הַמּוֹכֵר", "לְזַכּוֹת", "אֶלָּא", "לְבַעַל", "הַמָּעוֹת.", "לְפִיכָךְ", "אִם", "נָתַן", "אַחַת", "יְתֵירָה", "רִבִּי", "יוּדָה", "אוֹמֵר", "שֶׁל", "לוֹקֵחַ.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "שֶׁל", "שְׁנֵיהֶן.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוֹסֵי.", "תַּמָּן", "הוּא", "אוֹמֵר", "לֹא", "נִתְכַּוֵון", "הַמּוֹכֵר", "לְזַכּוֹת", "אֶלָּא", "לְבַעַל", "הַמָּעוֹת", "וְכָא", "אַתְּ", "אָמַר", "הָכֵין.", "כַּאן", "עַל", "יְדֵי", "מָעוֹתָיו", "שֶׁל", "זֶה", "וְעַל", "יְדֵי", "רַגְלָיו", "שֶׁל", "זֶה", "שְׁנֵיהֶן", "חוֹלְקִין."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 29).take 4 = ["רִבִּי", "יוּדָה", "אוֹמֵר", "לֹא"]) else
  false

theorem even (a b v : Nat) (x : bonus «rabbi-yose-b-chalafta» a b v) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (v=2*a ∧ v % 2=0) := by
  refine ⟨by decide, ?_⟩
  unfold bonus at *
  grind

theorem contrast (a b v : Nat) (x : bonus «rabbi-yose-b-chalafta» a b v) (y : v>0) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    (0<a ∧ 0<b ∧ ¬bonus «rabbi-yose-b-chalafta» v 0 v) := by
  refine ⟨by decide, ?_⟩
  unfold bonus at *
  grind

end Talmud.BonusAllocation
