import VerifiedTalmud.Catalog
/-! 1:1:21–22. The first flag marks an exempt host, the second that the host may yet become obligated. An old tree or one abroad never will; a consecrated tree may be redeemed, and the part planted as a fence may be reconsidered. He may hold with Rabbi: the first flag marks the law of the first three years rather than tithes, the second an intention other than food. Only there does intention decide. -/
namespace Talmud.GraftingOntoAnExemptTree
open Catalog

def paragraph21 : List String := ["סִיפְּקָהּ", "לִזְקֵינָה", "פָטוּר", "לְחוּץ", "לָאָרֶץ", "פָּטוּר.", "לְהֶקְדֵּשׁ", "חַיָיב", "לְצַד", "הַתַּחְתּוֹן", "לְצַד", "הָעֶלְיוֹן", "חַיָיב.", "לְהֶקְדֵּשׁ", "חַיָיב", "שֶׁהוּא", "רָאוּי", "לִפְדּוֹתוֹ", "וּלְחַיְיבוֹ.", "לְצַד", "הָעֶלְיוֹן", "חַיָיב", "שֶׁהוּא", "רָאוּי", "לַחֲשׁוֹב", "עָלָיו", "וּלְחַיְיבוֹ."]
def paragraph22 : List String := ["רִבִּי", "יוֹסֵי", "כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "אֲפִילוּ", "יִסְבּוֹר", "כְּרִבִּי", "עָרְלָה", "תְּלוּיָה", "לְדַעְתּוֹ", "וּמַעְשְׂרוֹת", "אֵינָן", "תְּלוּיִין", "לְדַעְתּוֹ."]

def words : List String := paragraph21 ++ paragraph22
abbrev graftObligated (hostExempt mayBecomeObligated : Bool) := !hostExempt || mayBecomeObligated
abbrev exemptByIntent (orlah intendedOtherwise : Bool) := orlah && intendedOtherwise

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 27).take 3 = ["רִבִּי", "יוֹסֵי", "כְּרַבָּן"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 29).take 4 = ["כְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  if p = «rabi» then decide ((words.drop 34).take 2 = ["יִסְבּוֹר", "כְּרִבִּי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 13).take 6 = ["לְהֶקְדֵּשׁ", "חַיָיב", "שֶׁהוּא", "רָאוּי", "לִפְדּוֹתוֹ", "וּלְחַיְיבוֹ."]) ∧
    (graftObligated true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 36).take 7 = ["עָרְלָה", "תְּלוּיָה", "לְדַעְתּוֹ", "וּמַעְשְׂרוֹת", "אֵינָן", "תְּלוּיִין", "לְדַעְתּוֹ."]) ∧
    (exemptByIntent false i = false ∧ (exemptByIntent true i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GraftingOntoAnExemptTree
