import VerifiedTalmud.Catalog
/-! 1:3:6–7. Act 1 is redeeming it for money and act 2 exchanging the money for food; the flag marks nearness to the Place. Ben Bivi is not linked. View 1 is that of Rabbi Yosei, for whom pulling completes it; view 2 is Rabbi Yudan’s, who requires a renewed dedication. Plain Rabbi Yosei of the Jerusalem Talmud is not linked. -/
namespace Talmud.RedeemFarSpendNear
open Catalog

def paragraph6 : List String := ["תַּנֵּי", "בֶּן", "בֵּיבַי", "וְנָתַתָּ", "אֶת", "הַכֶּסֶף", "בְּרִיחוּק", "מָקוֹם", "אַתָּה", "פוֹדֶהוּ.", "בְּקִירוּב", "מָקוֹם", "אֵין", "אַתְּ", "פוֹדֶהוּ.", "וְנָתַתָּ", "הַכֶּסֶף", "בְּקִירוּב", "מָקוֹם", "אַתָּה", "מְחַלְלוֹ", "וְאֵי", "אַתְּ", "מְחַלְלוֹ", "בְּרִיחוּק", "מָקוֹם."]
def paragraph7 : List String := ["רִבִּי", "יוֹסֵי", "בְשֵׁם", "שְׁמוּאֵל", "נִקְנֶה", "הַמִּקַּח.", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "כִּיפּוּרָה.", "אָמַר", "רִבִּי", "הִילָא", "מִן", "מַה", "דְתַנִּינָן", "יֹאכַל", "כְּנֶגְדָּן", "הָדָא", "אָמְרָה", "קָדְשׁוּ.", "אָמַר", "רִבִּי", "יוֹסֵי", "מִכֵּיוָן", "שֶׁמָּשַׁךְ", "נִקְנֶה", "הַמִּקַּח", "מִיכָּן", "וְאֵילַךְ", "מִקַּח", "אֶחָד", "הוּא.", "אָמַר", "רִבִּי", "יוּדָן", "צָרִיךְ", "לַחֲזוֹר", "וּלְהַקְדִּישׁוֹ.", "שֶׁהוּא", "סָבוּר", "לוֹמַר", "שֶׁמָּא", "קִידְּשׁוּ", "וְלֹא", "קִידְּשׁוּ."]

def words : List String := paragraph6 ++ paragraph7
abbrev allowed (act : Nat) (near : Bool) := if act = 1 then !near else near
abbrev settled (view : Nat) (pulled rededicated : Bool) := pulled && (view == 1 || rededicated)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 29).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 33).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 39).take 1 = ["הִילָא"]) else
  if p = «rabbi-yudan» then decide ((words.drop 62).take 1 = ["יוּדָן"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 6).take 9 = ["בְּרִיחוּק", "מָקוֹם", "אַתָּה", "פוֹדֶהוּ.", "בְּקִירוּב", "מָקוֹם", "אֵין", "אַתְּ", "פוֹדֶהוּ."]) ∧
    (allowed 1 false = true ∧ allowed 1 true = false ∧ allowed 2 true = true ∧ allowed 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yudan» = true ∧
     (words.drop 51).take 4 = ["מִכֵּיוָן", "שֶׁמָּשַׁךְ", "נִקְנֶה", "הַמִּקַּח"] ∧
     (words.drop 63).take 3 = ["צָרִיךְ", "לַחֲזוֹר", "וּלְהַקְדִּישׁוֹ."]) ∧
    (settled 1 true r = true ∧ (settled 2 true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RedeemFarSpendNear
