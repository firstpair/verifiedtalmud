import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DoubtReduction
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 4:6:6.
MODELING: Treat the initial two doubts as distinct objections that may be eliminated separately. Compare Mani’s count with the Caesarean report in Yose’s name. Do not infer a practical conclusion. -/

def count (objections : Nat) (removed : Nat) (leftOver : Nat) := objections=2 ∧ removed+leftOver=objections

def caesarea (p : Person) (leftOver : Nat) := p=«rabbi-yose-b-chanina» ∧ leftOver=0

def attribution6 : List String := ["רִבִּי", "אָחָא", "רִבִּי", "אִימִּי", "אָמַר.", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "שָׁאַל.", "מְלִיקַת", "הָעוֹף", "שֶׁלּוֹ", "מָהוּ", "שֶׁתֵּיאָכַל.", "עַד", "דְּאַתְּ", "מַקְשֵׁי", "לָהּ", "לִמְלִיקַת", "הָעוֹף", "קְשִׁיתָהּ", "לִשְׁחִיטַת", "הָעוֹף.", "תַּמָּן", "סָפֵק", "אֶחָד.", "וָכָא", "שְׁנֵי", "סְפֵיקוֹת.", "אָמַר", "רִבִּי", "מָנִי.", "וַאֲפִילוּ", "הָכָא", "סָפֵק", "אֶחָד", "הוּא.", "כְּהָדָא", "דְתַנֵּי.", "הַנּוֹחֵר", "וְהַמְעַקֵּר", "אֵין", "בּוֹ", "מִשּׁוּם", "שְׁחִיטַת", "חוּלִין", "בָּעֲזָרָה.", "רַבָּנִין", "דְּקַיְסָרִין", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "אֲפִילוּ", "סָפֵק", "אֶחָד", "אֵינוֹ.", "כְּמָאן", "דְּאָמַר.", "אֵין", "שְׁחִיטַת", "הָעוֹף", "מְחוּוֶּרֶת", "מִדְּבַר", "תּוֹרָה.", "וַיִּשְׁטְחוּ", "לָהֶם", "שָׁטוֹחַ.", "וַיִּשְׁטְחוּ", "לָהֶם", "שָׁחוּט."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-ammi» then decide ((attribution6.drop 2).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «mani-bird-offering» then decide ((attribution6.drop 31).take 2 = ["רִבִּי", "מָנִי."]) else
  false

theorem fullElimination (objections : Nat) (removed : Nat) (leftOver : Nat) : (participant «rav-aha» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «mani-bird-offering» = true) ∧
    (count objections removed leftOver → (caesarea «rabbi-yose-b-chanina» leftOver ↔ removed=2)) := by
  refine ⟨by decide, ?_⟩
  unfold count caesarea at *
  grind

theorem oneDoubt (objections : Nat) (removed : Nat) (leftOver : Nat) : (participant «rav-aha» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «mani-bird-offering» = true) ∧
    (count objections removed leftOver → leftOver=1 → removed=1 ∧ ¬caesarea «rabbi-yose-b-chanina» leftOver) := by
  refine ⟨by decide, ?_⟩
  unfold count caesarea at *
  grind

end Talmud.DoubtReduction
