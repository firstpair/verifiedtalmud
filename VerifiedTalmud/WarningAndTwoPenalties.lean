import VerifiedTalmud.Catalog
/-! 7:1:2. The two clauses about warning in Rabbi Yoḥanan’s initial reconciliation produce exactly one penalty, whichever value warning takes. Among the two outcomes, requiring exactly one allows both possible assignments. Each is realized by taking the first component as the warning status in the initial rule. -/
namespace Talmud.WarningAndTwoPenalties
open Catalog

def words : List String := ["הלכה:", "הָאוֹכֵל", "תְּרוּמָה", "מֵזִיד", "כו׳.", "תַּמָּן", "תַּנִּינָן", "אֵלּוּ", "הֵן", "הַלּוֹקִין", "וְהָתַנִּינָן", "אֵלּוּ", "נְעָרוֹת.", "הָכָא", "אַתְּ", "אָמַר", "לוֹקֶה.", "וְהָכָא", "אַתְּ", "אָמַר", "מְשַׁלֵּם.", "אָמַר", "רִבִּי", "יוֹחָנָן", "לִצְדָדִין", "הִיא", "מַתְנִיתִין", "אִם", "הִתְרוּ", "בוֹ", "לוֹקֶה.", "אִם", "לֹא", "הִתְרוּ", "בוֹ", "מְשַׁלֵּם.", "סָבַר", "רִבִּי", "יוֹחָנָן", "מֵימַר", "בִּמְקוֹם", "מַכּוֹת", "וְתַשְׁלוּמִין", "מְשַׁלֵּם", "וְאֵינוֹ", "לוֹקֶה.", "וְיִלְקֶה", "וִישַׁלֵּם.", "כְּדֵי", "רִשְׁעָתוֹ.", "רִשְׁעָה", "אַחַת", "אַתָּה", "מְחַיְיבוֹ.", "וְאֵי", "אַתָּה", "מְחַיְיבוֹ", "שְׁתֵּי", "רִשְׁעָיוֹת.", "וִישַׁלֵּם", "וְלֹא", "יִלְקֶה.", "בִּמְחַיְיבֵי", "שְׁתֵּי", "רִשְׁעָיוֹת", "הַכָּתוּב", "מְדַבֵּר", "וְהִפִּילוֹ", "הַשּׁוֹפֵט", "וְהִכָּהוּ", "לְפָנָיו", "כְּדֵי", "רִשְׁעָתוֹ", "בַּמִּסְפָּר."]

def alternatives (warned : Bool) := (warned, !warned)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 9 = ["אִם", "הִתְרוּ", "בוֹ", "לוֹקֶה.", "אִם", "לֹא", "הִתְרוּ", "בוֹ", "מְשַׁלֵּם."]) ∧
    ((alternatives w).1 ≠ (alternatives w).2) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 4 = ["רִשְׁעָה", "אַחַת", "אַתָּה", "מְחַיְיבוֹ."] ∧
     (words.drop 54).take 5 = ["וְאֵי", "אַתָּה", "מְחַיְיבוֹ", "שְׁתֵּי", "רִשְׁעָיוֹת."]) ∧
    (a ≠ b ↔ alternatives a = (a,b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WarningAndTwoPenalties
