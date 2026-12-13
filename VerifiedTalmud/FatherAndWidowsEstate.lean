import VerifiedTalmud.Catalog
/-! 4:7:1. The first opinion and Rabbi Yehuda differ about the father’s claim only when the father survives and there was a levirate marriage. The distinction between ḥalitza and marriage affects the father’s share only in the first opinion and only when the father is present. -/
namespace Talmud.FatherAndWidowsEstate
open Catalog

def words : List String := ["משנה:", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "הֲרֵי", "הוּא", "כְאֶחָד", "מִכָּל", "הָאַחִין", "לַנַּחֲלָה.", "וְאִם", "יֵשׁ", "שָׁם", "אָב", "הַנְּכָסִים", "שֶׁלָּאָב.", "הַכּוֹנֵס", "אֶת", "יְבִמְתּוֹ", "זָכָה", "בְנִיכְסֵי", "אָחִיו.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "אִם", "יֵשׁ", "שָׁם", "אָב", "הַנְּכָסִים", "שֶׁלָּאָב."]

def toFather (judah father married : Bool) := father && (judah || !married)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["וְאִם", "יֵשׁ", "שָׁם", "אָב", "הַנְּכָסִים", "שֶׁלָּאָב."] ∧
     (words.drop 21).take 13 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "אִם", "יֵשׁ", "שָׁם", "אָב", "הַנְּכָסִים", "שֶׁלָּאָב."]) ∧
    (toFather true f m ≠ toFather false f m ↔ f = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (j f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["הַחוֹלֵץ", "לִיבִמְתּוֹ", "הֲרֵי", "הוּא", "כְאֶחָד", "מִכָּל", "הָאַחִין", "לַנַּחֲלָה."] ∧
     (words.drop 15).take 6 = ["הַכּוֹנֵס", "אֶת", "יְבִמְתּוֹ", "זָכָה", "בְנִיכְסֵי", "אָחִיו."]) ∧
    (toFather j f false ≠ toFather j f true ↔ j = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases f <;> decide

end Talmud.FatherAndWidowsEstate
