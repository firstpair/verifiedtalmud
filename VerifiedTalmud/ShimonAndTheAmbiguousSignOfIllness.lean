import VerifiedTalmud.Catalog
/-! 3:5:2. The cited alternative allows illness even in an innocent woman. In a two-cause model an apparent positive sign without delayed punishment occurs precisely when that alternative is present alone. Allow illness independently of delay as in the cited teaching. No function of illness alone can always identify whether delay occurred, even among cases having just one modeled cause. -/
namespace Talmud.ShimonAndTheAmbiguousSignOfIllness
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אֵין", "הַזְּכוּת", "תּוֹלָה", "בְּמַיִם", "הַמָּרִים", "כול׳.", "רִבִּי", "אוֹמֵר", "הַזְּכוּת", "תּוֹלָה", "בְּמַיִם", "הַמְּאָרְרִים", "כול׳.", "אָמַר", "רַב", "הַמְנוּנָא.", "הַמִּתְנַוְונָה", "מוּתֶּרֶת", "לְבֵיתָהּ.", "וְאַתְיָיא", "כְהָדָא", "דְתַנֵּי.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "אֲפִילוּ", "טְהוֹרָה", "שֶׁשָּׁתָת", "סוֹפָהּ", "שֶׁהִיא", "מֵתָה", "בְתַחֲלוּאִים", "רָעִים.", "מִפְּנֵי", "שֶׁהִכְנִיסָה", "עַצְמָהּ", "לְמִסְפֵּק", "הַזֶּה", "הַמְרוּבֶּה."]

def ill (delayed other : Bool) := delayed || other

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 26).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 20).take 3 = ["הַמִּתְנַוְונָה", "מוּתֶּרֶת", "לְבֵיתָהּ."] ∧
     (words.drop 31).take 8 = ["אֲפִילוּ", "טְהוֹרָה", "שֶׁשָּׁתָת", "סוֹפָהּ", "שֶׁהִיא", "מֵתָה", "בְתַחֲלוּאִים", "רָעִים."]) ∧
    ((ill d a = true ∧ d = false) ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 4).take 5 = ["אֵין", "הַזְּכוּת", "תּוֹלָה", "בְּמַיִם", "הַמָּרִים"] ∧
     (words.drop 12).take 4 = ["הַזְּכוּת", "תּוֹלָה", "בְּמַיִם", "הַמְּאָרְרִים"] ∧
     (words.drop 31).take 3 = ["אֲפִילוּ", "טְהוֹרָה", "שֶׁשָּׁתָת"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ d, f (ill d (!d)) = d) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.ShimonAndTheAmbiguousSignOfIllness
