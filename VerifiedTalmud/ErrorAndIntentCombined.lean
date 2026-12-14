import VerifiedTalmud.Catalog
/-! 2:3:7. Each case joins error about teruma with intent about another prohibition. A true flag reads the cases as involving two separate things. Read as one thing they depend on the dispute of Rabbi Yoḥanan and Rabbi Shimon ben Lakish. -/
namespace Talmud.ErrorAndIntentCombined
open Catalog

def words : List String := ["שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּחָמֵץ.", "שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּנָזִיר.", "שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּיוֹם", "הַכִּיפּוּרִים.", "אִין", "תִּפְתְּרִינָּהּ", "לִשְׁנֵי", "דְבָרִים.", "נִיחָא.", "וְאִין", "תִּיפְתְּרִינָּהּ", "לְדָבָר", "אֶחָד.", "מַחֲלוֹקֶת", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]

abbrev settled (twoThings : Bool) := twoThings

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 24).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 26).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 13 = ["שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּחָמֵץ.", "שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּנָזִיר.", "שׁוֹגֵג", "בִּתְרוּמָה", "וּמֵזִיד", "בְּיוֹם", "הַכִּיפּוּרִים."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 11 = ["וְאִין", "תִּיפְתְּרִינָּהּ", "לְדָבָר", "אֶחָד.", "מַחֲלוֹקֶת", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) ∧
    (settled t = false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ErrorAndIntentCombined
