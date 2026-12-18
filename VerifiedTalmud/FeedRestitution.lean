import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:9. The Sages agree with Meir on the monetary component, six kav for a cow and four for a donkey.
MODEL: independent compensable cases added in whole kav. Isolate payment without modeling penalties.
-/
namespace Talmud.FeedRestitution
open Catalog

def amount (v : Person) (cows donkeys kav : Nat) :=
  v = «rabbi-meir» ∧ kav=6*cows+4*donkeys

def attribution9 : List String := ["וְהָתַנֵּי", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "מֵאִיר", "בְּגוֹנֵב", "חֶלְבּוֹ", "שֶׁל", "חֲבֵירוֹ", "שֶׁהוּא", "לוֹקֶה", "וּמְשַׁלֵּם", "שֶׁכֵּן", "הָאוֹכֵל", "חֶלְבּוֹ", "לוֹקֶה.", "וְהָתַנֵּי", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "מֵאִיר", "בְּגוֹנֵב", "תְּרוּמַת", "חֲבֵירוֹ", "שֶׁהוּא", "לוֹקֶה", "וּמְשַׁלֵּם", "שֶׁכֵּן", "הָאוֹכֵל", "תְּרוּמָתוֹ", "לוֹקֶה.", "וְהָתַנֵּי", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "מֵאִיר", "בְּחוֹסֵם", "פָּרָתוֹ", "שֶׁל", "חֲבֵירוֹ", "שֶׁהוּא", "לוֹקֶה", "וּמְשַׁלֵּם", "שֵׁשֶׁת", "קַבִּין", "לְפָרָה", "וְאַרְבָּעַת", "קַבִּין", "לַחֲמוֹר", "שֶׁכֵּן", "הַחוֹסֵם", "פָּרָתוֹ", "לוֹקֶה.", "אָמַר", "רִבִּי", "יוֹסֵי", "שֶׁכֵּן", "בִּמְחוּיָיבֵי", "מִיתוֹת.", "גָּנַב", "תְּרוּמַת", "הֶקְדֵּשׁ", "וַאֲכָלָהּ", "לוֹקֶה", "וּמְשַׁלֵּם", "מִכָּל", "מָקוֹם", "הִפְסִיד", "מָמוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution9.drop 54).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem range (heads total : Nat) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((∃ c d, c+d=heads ∧ amount «rabbi-meir» c d total) ↔
      4*heads ≤ total ∧ total ≤ 6*heads ∧ total%2=0) := by
  refine ⟨by decide, ?_⟩
  simp [amount]
  constructor
  · rintro ⟨c,d,_,_⟩
    omega
  · intro h
    exact ⟨(total-4*heads)/2, (6*heads-total)/2, by omega⟩

theorem identify (a b c d t : Nat)
    (h : amount «rabbi-meir» a b t) (k : amount «rabbi-meir» c d t) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((a+b=c+d ↔ a=c ∧ b=d) ∧ (a<c ↔ c+d<a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold amount at *
  omega

theorem exchange (a b t : Nat) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    (amount «rabbi-meir» (a+2) b t ↔ amount «rabbi-meir» a (b+3) t) := by
  refine ⟨by decide, ?_⟩
  simp [amount]
  omega

end Talmud.FeedRestitution
