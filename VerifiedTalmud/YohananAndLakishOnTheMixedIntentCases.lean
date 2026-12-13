import VerifiedTalmud.Catalog
/-! 3:1:15. All examples have the same three-word introduction. Removing it leaves three distinct descriptions of the second prohibition. Assign opposite answers to the one-item question and a common answer in the two-item case. Reversing the assignment leaves the latter invariant. No position is assigned to a particular sage. -/
namespace Talmud.YohananAndLakishOnTheMixedIntentCases
open Catalog

def words : List String := ["שׁוֹגֵג", "בִּתְרוּמָה", "וְמֵזִיד", "בְּחָמֵץ.", "שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּנָזִיר.", "שׁוֹגֵג", "בִּתְרוּמָה", "וְמֵזִיד", "בְּיוֹם", "הַכִּיפּוּרִים.", "אִין", "תִּפְתְּרִינָהּ", "בִּשְׁנֵי", "דְבָרִים", "נִיחָא.", "וְאִין", "תִּיפְתָּר", "בְּדָבָר", "אֶחָד", "מַחְלוֹקֶת", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def examples := [(words.drop 0).take 4,(words.drop 4).take 4,(words.drop 8).take 5].map (fun l => l.map letters)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["שׁוֹגֵג", "בִּתְרוּמָה", "וְמֵזִיד", "בְּחָמֵץ."] ∧
     (words.drop 6).take 2 = ["וּמֵזִיד", "בְּנָזִיר."] ∧
     (words.drop 10).take 3 = ["וְמֵזִיד", "בְּיוֹם", "הַכִּיפּוּרִים."]) ∧
    ((examples.map (fun l => l.take 3)).eraseDups.length = 1 ∧ (examples.map (fun l => l.drop 3)).eraseDups.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (one a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 3 = ["בִּשְׁנֵי", "דְבָרִים", "נִיחָא."] ∧
     (words.drop 20).take 3 = ["בְּדָבָר", "אֶחָד", "מַחְלוֹקֶת"] ∧
     (words.drop 24).take 5 = ["יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) ∧
    ((if one then a else true) ≠ (if one then !a else true) ↔ one = true) := by
  refine ⟨by decide, ?_⟩
  cases one <;> cases a <;> decide

end Talmud.YohananAndLakishOnTheMixedIntentCases
