import VerifiedTalmud.Catalog
/-! 9:3:9. Returning from the road, he says: I am sure these are not in my house. The flags mark the journey and the outcry. Hillel the Elder (hillel) cites “He will not be afraid of bad news.” The flag marks bad news. -/
namespace Talmud.HillelUnafraidOfBadNews
open Catalog

def words : List String := ["הָיָה", "בָא", "בַדֶּרֶךְ", "מַהוּ", "אוֹמֵר", "בָּטוּחַ", "אָנִי", "שֶׁאֵין", "אֵלּוּ", "בְּתוֹךְ", "בֵּיתִי.", "הִלֵּל", "הַזָּקֵן", "אוֹמֵר", "מִשְּׁמוּעָה", "רָעָה", "לֹא", "יִירָא."]

abbrev confident (travelling heardCry : Bool) : Bool := travelling && heardCry
abbrev afraid (p : Person) (badNews : Bool) : Bool := if p = «hillel» then false else badNews

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 11).take 1 = ["הִלֵּל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «hillel» = true ∧
     (words.drop 0).take 10 = ["הָיָה", "בָא", "בַדֶּרֶךְ", "מַהוּ", "אוֹמֵר", "בָּטוּחַ", "אָנִי", "שֶׁאֵין", "אֵלּוּ", "בְּתוֹךְ"]) ∧
    (confident true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «hillel» = true ∧
     (words.drop 11).take 7 = ["הִלֵּל", "הַזָּקֵן", "אוֹמֵר", "מִשְּׁמוּעָה", "רָעָה", "לֹא", "יִירָא."]) ∧
    (afraid «hillel» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HillelUnafraidOfBadNews
