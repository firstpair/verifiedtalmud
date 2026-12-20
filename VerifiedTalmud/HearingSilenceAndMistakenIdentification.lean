import VerifiedTalmud.Catalog
/-! 11:5:2. The opening words match the next Mishnah. Check only which responses are included by the repeated “even”. No equivalence of silence and immediate confirmation is assumed. Test the possible backward attachment separately. Under that reading apply the requirement to act again to both included responses when the fruit was misidentified. -/
namespace Talmud.HearingSilenceAndMistakenIdentification
open Catalog

def words : List String := ["הלכה:", "אָמְרָה", "קוֹנָם", "תְּאֵינִים", "וַעֲנָבִים", "אֵילּוּ", "כול׳.", "אֲפִילוּ", "שָׁמַע", "וְשָׁתַק.", "אֲפִילוּ", "שָׁמַע", "וְקִיֵים."]
def context11s5p1 : List String := ["משנה:", "נָדְרָה", "אִשְׁתּוֹ", "וְסָבוּר", "שֶׁנָּדְרָה", "בִתּוֹ.", "נָדְרָה", "בִתּוֹ", "וְסָבוּר", "שֶׁנָּדְרָה", "אִשְׁתּוֹ.", "נָדְּרָה", "בַנָּזִיר", "וְסָבוּר", "שֶׁגָּדְרָה", "בַקָּרְבָּן.", "נָדְּרָה", "בַקָּרְבָּן", "וְסָבוּר", "שֶׁנָּדְרָה", "בַנָּזִיר.", "נָדְרָה", "מִן", "הַתְּאֵינִים", "וְסָבוּר", "שֶׁנָּדְרָה", "מִן", "הָעֲנָבִים.", "מִן", "הָעֲנָבִים", "וְסָבוּר", "שֶׁנָּדְרָה", "מִן", "הַתְּאֵינִים.", "הֲרֵי", "זֶה", "יַחֲזוֹר", "וְיָפֵר."]
def context11s6p1 : List String := ["משנה:", "אָמְרָה", "קוֹנָם", "תְּאֵינִים", "וַעֲנָבִים", "אֵילּוּ", "שֶׁאֵינִי", "טוֹעֶמֶת", "קִיֵים", "לַתְּאֵינִים", "כּוּלּוֹ", "קִיֵים.", "הֵיפֵר", "עַל", "הַתְּאֵינִים", "אֵינוֹ", "מוּפָר", "עַד", "שֶׁיָּפֵר", "אַף", "לָעֲנָבִים.", "אָמְרָה", "קוֹנָם", "תְּאֵינִים", "שֶׁאֵינִי", "טוֹעֶמֶת", "וָעֲנָבִים", "שֶׁאֵינִי", "טוֹעֶמֶת", "הֲרֵי", "אֵילּוּ", "שְׁנֵי", "נְדָרִים."]


inductive Heard where
  | silent | affirmed
  deriving DecidableEq
def namedResponse (r : Heard) := decide (r = .affirmed)
def covered (r : Heard) := decide (r = .silent ∨ r = .affirmed)
def revisit (r : Heard) (mistaken : Bool) := covered r && mistaken

theorem bothResponses (r : Heard) :
    ((context11s6p1.drop 8).take 4 = ["קִיֵים", "לַתְּאֵינִים", "כּוּלּוֹ", "קִיֵים."] ∧
     (words.drop 1).take 6 = ["אָמְרָה", "קוֹנָם", "תְּאֵינִים", "וַעֲנָבִים", "אֵילּוּ", "כול׳."] ∧
     (words.drop 7).take 6 = ["אֲפִילוּ", "שָׁמַע", "וְשָׁתַק.", "אֲפִילוּ", "שָׁמַע", "וְקִיֵים."]) ∧
    (covered r = true ∧ (namedResponse r ≠ covered r ↔ r = .silent)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem fruitError (e : Bool) :
    ((context11s5p1.drop 21).take 7 = ["נָדְרָה", "מִן", "הַתְּאֵינִים", "וְסָבוּר", "שֶׁנָּדְרָה", "מִן", "הָעֲנָבִים."] ∧
     (context11s5p1.drop 34).take 4 = ["הֲרֵי", "זֶה", "יַחֲזוֹר", "וְיָפֵר."] ∧
     (words.drop 7).take 6 = ["אֲפִילוּ", "שָׁמַע", "וְשָׁתַק.", "אֲפִילוּ", "שָׁמַע", "וְקִיֵים."]) ∧
    (revisit .silent e = revisit .affirmed e ∧ (revisit .silent e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.HearingSilenceAndMistakenIdentification
