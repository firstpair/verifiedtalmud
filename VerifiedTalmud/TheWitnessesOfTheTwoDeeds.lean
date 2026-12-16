import VerifiedTalmud.Catalog
/-! 10:1:3. The rabbis of Caesarea give two witnesses for a simple deed and three for a knotted one. Compare the prescribed counts without addressing excess signatures. Use true for the back and false for the interior. Neither reversed placement matches this prescription. Separate opinions on converting a deed are outside the test. -/
namespace Talmud.TheWitnessesOfTheTwoDeeds
open Catalog

def words : List String := ["וְרַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "וָאֶקַּח", "אֶת", "סֵפֶר", "הַמִּקְנָה.", "זֶה", "הַפָּשׁוּט.", "וְאֶת", "הֶחָתוּם.", "זֶה", "הַמְקוּשָּׁר.", "וְאֶת", "הַגָּלוּי.", "זֶה", "הַפָּשׁוּט", "שֶׁבַּמְקוּשָּׁר.", "וְאֶת", "הַמִּצְוָה", "וְאֶת", "הַחֻקִּים.", "שֶׁבֵּין", "זֶה", "לָזֶה.", "אֶלָּא", "שֶׁזֶּה", "בִשְׁנַיִם", "וְזֶה", "בִשְׁלֹשָׁה.", "וְזֶה", "מִתּוֹכוֹ", "וְזֶה", "מֵאֲחוֹרָיו."]

abbrev form1000 (knotted : Bool) := if knotted then (3, true) else (2, false)
abbrev matches1000 (k : Bool) (n : Nat) (back : Bool) := form1000 k = (n, back)

theorem textualCase (a b : Bool) :
    ((words.drop 7).take 2 = ["זֶה", "הַפָּשׁוּט."] ∧
     (words.drop 11).take 2 = ["זֶה", "הַמְקוּשָּׁר."] ∧
     (words.drop 25).take 5 = ["אֶלָּא", "שֶׁזֶּה", "בִשְׁנַיִם", "וְזֶה", "בִשְׁלֹשָׁה."]) ∧
    ((form1000 a).1 = (form1000 b).1 ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (k : Bool) (n : Nat) :
    ((words.drop 30).take 4 = ["וְזֶה", "מִתּוֹכוֹ", "וְזֶה", "מֵאֲחוֹרָיו."]) ∧
    (¬ matches1000 k n (!k)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> simp [matches1000, form1000]

end Talmud.TheWitnessesOfTheTwoDeeds
