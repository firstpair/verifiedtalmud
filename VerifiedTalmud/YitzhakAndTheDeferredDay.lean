import VerifiedTalmud.Catalog
/-! 19:1:6. The two replies have exactly the same last two words. The second follows a longer exchange. A search of every two-word window finds no third occurrence of the ruling. Read the two identical replies as lower bounds measured from the same day. Enforcing both permits exactly one date excluded by treating them as successive delays, namely the following day. -/
namespace Talmud.YitzhakAndTheDeferredDay
open Catalog

def words : List String := ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "הוֹרֵי", "לַהֲבִיאָן", "דֶּרֶךְ", "מִנְעָלִין.", "רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "הוֹרֵי", "לַעֲשׂוֹת", "חוֹלָה", "וְלַהֲבִיאָן", "דֶּרֶךְ", "מִנְעָלִין.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדַּוּמָא", "הֲוָה", "לֵיהּ", "עוֹבְדָא", "לְמִיגְזוֹר", "לְרַב", "שִׁשָׁעָה", "בְּרֵיהּ.", "אַנְשׁוֹן", "מַיְיתֵי", "אִוזְמֵל.", "שָׁאַל", "לְרִבִּי", "מָנָא.", "אָמַר", "לוֹ.", "יִדָּחֶה", "לְמָחָר.", "שָׁאַל", "לְרִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר.", "אֲמַר", "לוֹן.", "מִישְׁחוֹק", "קוֹנְדִיטוֹן", "לָא", "אַנְשִׁיתוֹן", "וּמַיְיתֵי", "אִוזְמֵיל", "אַנְשִׁיתוֹן.", "יִדָּחֶה", "לְמָחָר."]

def answer (p : Nat) := (words.drop p).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 40).take 4 = ["לְרִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 32).take 3 = ["שָׁאַל", "לְרִבִּי", "מָנָא."] ∧
     (words.drop 37).take 2 = ["יִדָּחֶה", "לְמָחָר."] ∧
     (words.drop 39).take 5 = ["שָׁאַל", "לְרִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר."]) ∧
    (((List.range words.length).filter fun p => answer p == answer 37) = [37,53] ∧ answer 37 = words.drop 53) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d x : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-yitzhak-b-elazar» = true ∧
     (words.drop 46).take 4 = ["מִישְׁחוֹק", "קוֹנְדִיטוֹן", "לָא", "אַנְשִׁיתוֹן"] ∧
     (words.drop 37).take 2 = ["יִדָּחֶה", "לְמָחָר."]) ∧
    (answer 37 = answer 53 ∧ ((d+1 ≤ x ∧ d+1 ≤ x ∧ ¬ (d+1)+1 ≤ x) ↔ x = d+1)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, by omega⟩

end Talmud.YitzhakAndTheDeferredDay
