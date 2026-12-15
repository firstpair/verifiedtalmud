import VerifiedTalmud.Catalog
/-! 3:1:1. Flags: the item is made from grain; Rebbi Eliezer’s view; the item is women’s make-up. He adds make-up; the rule is that whatever is made from grain is removed. 1 stands for a warning only, 2 would be extirpation; these compounds carry a warning and no extirpation. Rebbi Eliezer of the Mishnah is rabbi-eliezer-b-hyrcanus. -/
namespace Talmud.LeavenInBeerKutahAndWomensMakeup
open Catalog

def words : List String := ["משנה:", "וָאֵילּוּ", "עוֹבְרִין", "בַּפֶּסַח", "כּוּתָּח", "הַבַּבְלִי", "וְשֵׁכָר", "הַמָּדִי", "וְחוֹמֶץ", "הָאֲדוֹמִי", "וְזִיתוֹם", "הַמִּצְרִי", "וְזוּמָן", "שֶׁל", "צַבָּעִין", "וַעֲמִילָן", "שֶׁל", "טַבָּחִין", "וְקוֹלָּן", "שֶׁל", "סוֹפְרִים.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "אַף", "תַּכְשִׁיטֵי", "נָשִׁים.", "זֶה", "הַכְּלָל", "כָּל", "שֶׁהוּא", "מִין", "דָּגָן", "הֲרֵי", "זֶה", "עוֹבֵר", "בַפֶּסַח", "הֲרֵי", "אֵילּוּ", "בְאַזְהָרָה", "וְאֵין", "בָּהֶן", "מִשּׁוּם", "כָּרֵת:"]

abbrev removed (fromGrain : Bool) (eliezerView : Bool) (makeup : Bool) : Bool := fromGrain || (eliezerView && makeup)
abbrev penalty (graincompound : Bool) : Nat := if graincompound then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 21).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 21).take 6 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "אַף", "תַּכְשִׁיטֵי", "נָשִׁים."]) ∧
    (removed true e m = true ∧ removed false true true = true ∧ removed false false m = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 7 = ["הֲרֵי", "אֵילּוּ", "בְאַזְהָרָה", "וְאֵין", "בָּהֶן", "מִשּׁוּם", "כָּרֵת:"]) ∧
    (penalty true = 1 ∧ penalty false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenInBeerKutahAndWomensMakeup
