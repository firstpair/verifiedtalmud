import VerifiedTalmud.Catalog
/-! 1:1:1. Counting from the first day of Sukkot and taking the closing festival day as day eight, the two starting rules diverge on days one through seven. Every day admitted by Rabbi Yehoshua’s starting condition already satisfies Rabbi Eliezer’s. This compares the starts alone. -/
namespace Talmud.MentionOfRainAtTheFestival
open Catalog

def words : List String := ["משנה:", "מֵאֵימָתַי", "מַזְכִּירִין", "גְּבוּרוֹת", "גְּשָׁמִים", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "מִיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "וְרִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "מִיּוֹם", "טוֹב", "הָאַחֲרוֹן.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "הוֹאִיל", "וְאֵין", "הַגְּשָׁמִים", "סִימַן", "בְּרָכָה", "בֶּחָג", "לָמָה", "הוּא", "מַזְכִּיר.", "אָמַר", "לוֹ", "רַבִּי", "אֱלִיעֶזֶר", "אַף", "הוּא", "אֵינוֹ", "אוֹמֵר", "אֶלָּא", "מַשִּׁיב", "הָרוּחַ", "וּמוֹרִיד", "הַגֶּשֶׁם", "בְּעוֹנָתוֹ.", "אָמְרוּ", "לוֹ", "אִם", "כֵּן", "לְעוֹלָם", "יְהֵא", "מַזְכִּיר:"]

def fromFirst (day : Nat) := 1 ≤ day
def fromLast (day : Nat) := 8 ≤ day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["רִבִּי", "אֱלִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 20).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 14 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "מִיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג", "וְרִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "מִיּוֹם", "טוֹב", "הָאַחֲרוֹן."]) ∧
    ((fromFirst d ∧ ¬ fromLast d) ↔ 1 ≤ d ∧ d ≤ 7) := by
  refine ⟨by decide, ?_⟩
  unfold fromFirst fromLast
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 8).take 5 = ["מִיוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁל", "חָג"] ∧
     (words.drop 16).take 3 = ["מִיּוֹם", "טוֹב", "הָאַחֲרוֹן."]) ∧
    (fromLast d → fromFirst d) := by
  refine ⟨by decide, ?_⟩
  unfold fromLast fromFirst
  omega

end Talmud.MentionOfRainAtTheFestival
