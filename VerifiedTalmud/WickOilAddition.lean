import VerifiedTalmud.Catalog
/-! 11:5:10. A true flag would mean the wick must be wrung out first. Reading the reply as allowing added oil is an inference from the exchange. The question is whether ordinary oil may be added for lighting. -/
namespace Talmud.WickOilAddition
open Catalog

def words : List String := ["גַּמְלִיאֵל", "זוּגָא", "שָׁאַל", "לְרִבִּי", "יָסָא", "מַהוּ", "לְהוֹסִיף", "שֶׁמֶן", "חוּלִין", "וּלְהַדְלִיק.", "אָמַר", "לֵיהּ", "לֹא", "תַנֵּי", "רִבִּי", "הוֹשַׁעְיָה", "אֶלָּא", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לְמַצּוֹתוֹ."]

abbrev mayAdd (mustWring : Bool) := !mustWring

def inPassage (p : Person) : Bool :=
  if p = «gamliel-the-twin» then decide ((words.drop 0).take 2 = ["גַּמְלִיאֵל", "זוּגָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 4).take 1 = ["יָסָא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 15).take 1 = ["הוֹשַׁעְיָה"]) else
  false

theorem textualCase  :
    (inPassage «gamliel-the-twin» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 17).take 4 = ["אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לְמַצּוֹתוֹ."]) ∧
    (mayAdd false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «gamliel-the-twin» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 5).take 5 = ["מַהוּ", "לְהוֹסִיף", "שֶׁמֶן", "חוּלִין", "וּלְהַדְלִיק."]) ∧
    (mayAdd w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WickOilAddition
