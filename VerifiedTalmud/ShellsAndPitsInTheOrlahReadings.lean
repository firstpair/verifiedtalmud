import VerifiedTalmud.Catalog
/-! 3:1:2. Both include the shell. The exposition of enveloping includes pits as well, prompting a question for the narrower reading. The alternative accepts either the shell surrounding the fruit or the pit surrounded by it. -/
namespace Talmud.ShellsAndPitsInTheOrlahReadings
open Catalog

def words : List String := ["הלכה:", "בֶּגֶד", "שֶׁצְּבָעוֹ", "בִּקְלִיפֵּי", "עָרְלָה", "יִדָּלֵק", "כול׳.", "כְּתִיב", "וַעֲרַלְתֶּם", "עָרְלָתוֹ", "אֶת", "פִּרְיוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי", "בְּסָמוּךְ", "לְפִירְיוֹ.", "אִית", "תַּנָּיֵי", "תַנֵּי", "בְּעוֹרֵל", "אֶת", "פִּרְיוֹ.", "מָאן", "דְּאָמַר", "בְּעוֹרֵל", "אֶת", "פִּרְיוֹ", "קְלִיפִּין", "וְגַרְעִינִין", "בְּמַשְׁמַע.", "מָאן", "דְּאָמַר", "בְּסָמוּךְ", "לְפִרְיוֹ", "קְלִיפִּין", "בְּמַשְׁמַע", "וְלֹא", "גַרְעִינִין.", "וְגַרְעִינִין", "מְנַיִין.", "הֲוִי", "סוֹפָךְ", "מֵימָר", "אֶת", "פִּרְיוֹ", "בְּסָמוּךְ", "לְפִרְיוֹ.", "אִית", "דְּבָעֵי", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "וַעֲרַלְתֶּם", "עָרְלָתוֹ", "אֶת", "פִּרְיוֹ", "דָּבָר", "שֶׁהוּא", "עוֹרֵל", "אֶת", "פִּרְייוֹ", "וּפִרְייוֹ", "עוֹרְלוֹ."]

abbrev included509 (enveloping pit : Bool) := !pit || enveloping
abbrev reciprocal509 (outside inside : Bool) := outside || inside

theorem textualCase (p : Bool) :
    ((words.drop 23).take 8 = ["מָאן", "דְּאָמַר", "בְּעוֹרֵל", "אֶת", "פִּרְיוֹ", "קְלִיפִּין", "וְגַרְעִינִין", "בְּמַשְׁמַע."] ∧
     (words.drop 31).take 8 = ["מָאן", "דְּאָמַר", "בְּסָמוּךְ", "לְפִרְיוֹ", "קְלִיפִּין", "בְּמַשְׁמַע", "וְלֹא", "גַרְעִינִין."]) ∧
    (included509 true p ≠ included509 false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 57).take 7 = ["דָּבָר", "שֶׁהוּא", "עוֹרֵל", "אֶת", "פִּרְייוֹ", "וּפִרְייוֹ", "עוֹרְלוֹ."]) ∧
    (reciprocal509 a b = reciprocal509 b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ShellsAndPitsInTheOrlahReadings
