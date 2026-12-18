import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SevenBurnYears
open Catalog
set_option autoImplicit false

def burn (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<a ∧ 0<b ∧ a+b=7)

def attribution12 : List String := ["רִבִּי", "בְּרֶכְיָה", "שָׁאַל", "לְרִבִּי", "חֶלְבּוֹ.", "רִבִּי", "חֶלְבּוֹ", "שָׁאַל", "לְרִבִּי", "אִימִּי.", "רִבִּי", "אִימִּי", "שָׁאַל", "לְרִבִּי", "אֶלְעָזָר.", "רִבִּי", "אֶלְעָזָר", "לְרִבִּי", "חֲנִינָה.", "וְאִית", "דְּאָמְרִין.", "רִבִּי", "חֲנִינָה", "שָׁאַל", "לְרִבִּי", "יְהוֹשֻׁעַ.", "וַאֲפִילוּ", "כְגוֹן", "יָרָבְעָם", "וַחֲבֵירָיו.", "אָמַר", "לֵיהּ.", "גָּפְרִית", "וָמֶלַח", "שְׂרֵיפָה", "כָל", "אַרְצָהּ.", "אָמַר", "רִבִּי", "בְּרֶכְיָה.", "מַה", "הֵין", "דִּשְׁאִיל", "לְהוֹן", "לֹא", "שְׁמַעִינָן", "מִינָּהּ", "כְּלוּם.", "מָהוּ", "כְדוֹן.", "כֵּיוָן", "שֶׁנִּשְׂרְפָה", "אֶרֶץ", "יִשְׂרָאֵל", "נַעֲשֶׂה", "בָהֶן", "מִידַּת", "הַדִּין.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "יוּדָה.", "שֶׁבַע", "שָׁנִים", "עָשְׂתה", "אֶרֶץ", "יִשְׂרָאֵל", "נִשְׂרְפָה.", "הָדָא", "הִיא", "דִּכְתִיב", "וְהִגְבִּיר", "בְּרִית", "לָרַבִּים", "שָׁבוּעַ", "אֶחָד.", "שתים", "שֶׁבָּהּ", "מַה", "הָיוּ", "עוֹשִׂין.", "מַטְלִיּוֹת", "מַטְלִיּוֹת", "הָיְתָה", "נִשְׂרֶפֶת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((attribution12.drop 0).take 3 = ["רִבִּי", "בְּרֶכְיָה", "שָׁאַל"]) else
  if p = «rabbi-helbo» then decide ((attribution12.drop 5).take 3 = ["רִבִּי", "חֶלְבּוֹ", "שָׁאַל"]) else
  if p = «rabbi-ammi» then decide ((attribution12.drop 10).take 3 = ["רִבִּי", "אִימִּי", "שָׁאַל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution12.drop 15).take 3 = ["רִבִּי", "אֶלְעָזָר", "לְרִבִּי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution12.drop 21).take 3 = ["רִבִּי", "חֲנִינָה", "שָׁאַל"]) else
  if p = «joshua-on-jeroboam» then decide ((attribution12.drop 24).take 2 = ["לְרִבִּי", "יְהוֹשֻׁעַ."]) else
  if p = «yerovam-(son-of-nebat)» then decide ((attribution12.drop 28).take 1 = ["יָרָבְעָם"]) else
  if p = «daniel» then decide ((attribution12.drop 71).take 5 = ["וְהִגְבִּיר", "בְּרִית", "לָרַבִּים", "שָׁבוּעַ", "אֶחָד."]) else
  false

theorem split (a b : Nat) (x : burn «rabbi-yehudah-b-ilai» a b) : (participant «rabbi-berekhyah» = true ∧
     participant «rabbi-helbo» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «joshua-on-jeroboam» = true ∧
     participant «yerovam-(son-of-nebat)» = true ∧
     participant «daniel» = true) ∧
    ((a≤3 ∧ 4≤b) ∨ (b≤3 ∧ 4≤a)) := by
  refine ⟨by decide, ?_⟩
  unfold burn at *
  grind

theorem regional (a b : Nat) (x : burn «rabbi-yehudah-b-ilai» a b) : (participant «rabbi-berekhyah» = true ∧
     participant «rabbi-helbo» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «joshua-on-jeroboam» = true ∧
     participant «yerovam-(son-of-nebat)» = true ∧
     participant «daniel» = true) ∧
    (a<7 ∧ b<7 ∧ (a=6 ↔ b=1)) := by
  refine ⟨by decide, ?_⟩
  unfold burn at *
  grind

end Talmud.SevenBurnYears
