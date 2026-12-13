import VerifiedTalmud.Catalog
/-! 2:1:3. Take Rabbi Abun’s example as an exception to the general objection to majority evidence in monetary cases. Holding independent evidence fixed, the exception can change a decision precisely if independent proof is lacking and the majority is strict. In this case-sensitive model the same majority can be insufficient in one setting and sufficient in another. No single numerical threshold reproduces the two outcomes on the same evidence. This does not assign actual probabilities to the examples. -/
namespace Talmud.AbbahuAndTheExceptionOfTheCamels
open Catalog

def words : List String := ["וְהַלֵּךְ", "אַחַר", "הָרוֹב", "וְרוֹב", "הַנִּישְּׂאוֹת", "בְּתוּלוֹת", "נִישְּׂאוֹת.", "אֱמוֹר", "מֵעַתָּה.", "בְּתוּלָה", "נִישֵּׂאת.", "זֹאת", "אוֹמֶרֶת", "שֶׁלֹּא", "הִילְּכוּ", "לְמִידַּת", "הַדִּין", "וּלְמָמוֹן", "אַחַר", "הָרוֹב.", "תַּמָּן", "תַּנִּינָן.", "שׁוֹר", "שֶׁנָּגַח", "אֶת", "הַפָּרָה", "וְנִמְצָא", "עוֹבְּרָהּ", "בְּצִידָּהּ.", "וְכִי", "רוֹב", "הַפָּרוֹת", "מַפִּילוֹת.", "אֱמוֹר.", "מַחְמַת", "נְגִיחָה", "הִפִּילָה.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "זֹאת", "אוֹמֶרֶת", "שֶׁלֹּא", "הִילְּכוּ", "לְמִידַּת", "הַדִּין", "וּלְמָמוֹן", "אַחַר", "הָרוֹב.", "אָמַר", "רִבִּי", "אָבוּן.", "וּבְדָבָר", "אֶחָד", "הִלְּכוּ", "בְּמִידַּת", "הַדִּין", "וּלְמָמוֹן", "אַחַר", "הָרוֹב.", "כְּהָדָא", "דְתַנֵּי", "רִבִּי", "אָחָא.", "גָּמָל", "שֶׁהָיָה", "אוֹחֵר", "בֵּין", "הַגְּמָלִים", "וְנִמְצָא", "שָׁם", "אֶחָד", "מֵהֶן", "מֵת.", "חַיָיב.", "אֲנִי", "אוֹמֵר.", "אוֹתוֹ", "שֶׁהָיָה", "אוֹחֵר", "נְשָׁכוֹ."]

def decides (other exception : Bool) (support total : Nat) := other = true ∨ (exception = true ∧ total < 2 * support)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 38).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 50).take 2 = ["רִבִּי", "אָבוּן."]) else
  false

theorem textualCase (e : Bool) (a t : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 13).take 7 = ["שֶׁלֹּא", "הִילְּכוּ", "לְמִידַּת", "הַדִּין", "וּלְמָמוֹן", "אַחַר", "הָרוֹב."] ∧
     (words.drop 52).take 3 = ["וּבְדָבָר", "אֶחָד", "הִלְּכוּ"] ∧
     (words.drop 64).take 5 = ["גָּמָל", "שֶׁהָיָה", "אוֹחֵר", "בֵּין", "הַגְּמָלִים"]) ∧
    ((decides e true a t ∧ ¬ decides e false a t) ↔ e = false ∧ t < 2*a) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [decides]

theorem consequence (a t : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 3).take 4 = ["וְרוֹב", "הַנִּישְּׂאוֹת", "בְּתוּלוֹת", "נִישְּׂאוֹת."] ∧
     (words.drop 29).take 4 = ["וְכִי", "רוֹב", "הַפָּרוֹת", "מַפִּילוֹת."] ∧
     (words.drop 77).take 4 = ["אוֹתוֹ", "שֶׁהָיָה", "אוֹחֵר", "נְשָׁכוֹ."]) ∧
    (t < 2*a → ¬ ∃ n, ∀ x, decides false x a t ↔ n ≤ a) := by
  refine ⟨by decide, ?_⟩
  rintro h ⟨n,g⟩; have k := (g false).2 ((g true).1 (Or.inr ⟨rfl,h⟩)); simp [decides] at k

end Talmud.AbbahuAndTheExceptionOfTheCamels
