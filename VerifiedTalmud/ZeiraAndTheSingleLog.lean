import VerifiedTalmud.Catalog
/-! 8:5:2. In the analogy to Rabbi Zeira’s question on rain, the proposed singular and plural minima give opposite answers for exactly one log. If each of the two independent contributions meets the singular minimum identified in Rabbi Elazar’s reasoning, together they meet the plural minimum. -/
namespace Talmud.ZeiraAndTheSingleLog
open Catalog

def words : List String := ["הלכה:", "עַד", "הַגְּשָׁמִים", "כול׳.", "רִבִּי", "זְעוּרָא", "בָעֵי.", "אָמַר.", "עַד", "הַגֶּשֶׁם.", "אָסוּר", "עַד", "שֶׁיָּרַד", "הַגֶּשֶׁם", "אַחֵר.", "תַּמָּן", "תַּנִּינָן.", "הָאוֹמֵר.", "הֲרֵי", "עָלַי", "עֵצִים.", "לֹא", "יִפְחוֹת", "מִשְּׁנֵי", "גֵיזֵירֵי", "עֵצִים.", "רִבִּי", "יוֹסֵי", "בִּרְבִי", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל", "בָּעֵי.", "הֲרֵי", "עָלַי", "עֵץ.", "מֵבִיא", "גֵּיזָר", "אֶחָד.", "אָמַר", "רִבִּי", "לָעְזָר.", "מַתְנִיתָא", "אָמְרָה", "כֵן", "שֶׁזֶּה", "קָרְבָּן", "בִּפְנֵי", "עַצְמוֹ", "וְזֶה", "קָרְבָּן", "בִּפְנֵי", "עַצְמוֹ.", "דְּתַנִינָן", "תַּמָּן.", "וּשְׁנַיִם", "בְּיָדָן", "שְׁנֵי", "גֵיזֵירֵי", "עֵצִים.", "כְּדֵי", "לְרַבּוֹת", "בָּעֵצִים."]

def enough (plural : Bool) (logs : Nat) := (if plural then 2 else 1) ≤ logs

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 42).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 5 = ["לֹא", "יִפְחוֹת", "מִשְּׁנֵי", "גֵיזֵירֵי", "עֵצִים."] ∧
     (words.drop 35).take 6 = ["הֲרֵי", "עָלַי", "עֵץ.", "מֵבִיא", "גֵּיזָר", "אֶחָד."]) ∧
    ((enough false n ∧ ¬ enough true n) ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  simp
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 47).take 8 = ["שֶׁזֶּה", "קָרְבָּן", "בִּפְנֵי", "עַצְמוֹ", "וְזֶה", "קָרְבָּן", "בִּפְנֵי", "עַצְמוֹ."] ∧
     (words.drop 57).take 5 = ["וּשְׁנַיִם", "בְּיָדָן", "שְׁנֵי", "גֵיזֵירֵי", "עֵצִים."]) ∧
    (enough false a → enough false b → enough true (a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold enough
  simp
  omega

end Talmud.ZeiraAndTheSingleLog
