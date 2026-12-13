import VerifiedTalmud.Catalog
/-! 7:1:2. Both the comprehension reading and a reading also requiring direct speech fail without understanding. Model the conditions on the warning alone. Compare comprehension alone with comprehension plus Rabbi Yonatan’s direct-address restriction. The added restriction matters precisely for understood speech through an intermediary. -/
namespace Talmud.UnderstoodWithoutInterpreter
open Catalog

def words : List String := ["הלכה:", "אֵילּוּ", "נֶאֱמָרִין", "כול׳.", "כְּתִיב", "וְאָמַר", "הַכֹּהֵן", "לָאִשָּׁה.", "בְּכָל", "לָשׁוֹן", "שֶׁהִיא", "שׁוֹמַעַת.", "דִּבְרֵי", "רִבִּי", "יֹאשִׁיָּה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹנָתָן.", "וְאִם", "אֵינָהּ", "שׁוֹמַעַת", "וְלָמָּה", "הִיא", "עוֹנָה", "אַחֲרָיו", "אָמֵן.", "אֶלָּא", "שֶׁלֹּא", "יֹאמַר", "לָהּ", "עַל", "יְדֵי", "תּוּרְגְּמָן."]

def meets (direct understood : Bool) := direct && understood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 13).take 2 = ["רִבִּי", "יֹאשִׁיָּה."]) else
  if p = «rabbi-yonatan» then decide ((words.drop 17).take 2 = ["רִבִּי", "יוֹנָתָן."]) else
  false

theorem textualCase (direct : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 8).take 4 = ["בְּכָל", "לָשׁוֹן", "שֶׁהִיא", "שׁוֹמַעַת."] ∧
     (words.drop 19).take 8 = ["וְאִם", "אֵינָהּ", "שׁוֹמַעַת", "וְלָמָּה", "הִיא", "עוֹנָה", "אַחֲרָיו", "אָמֵן."]) ∧
    (meets direct false = false) := by
  refine ⟨by decide, ?_⟩
  cases direct <;> decide

theorem consequence (direct understood : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 28).take 6 = ["שֶׁלֹּא", "יֹאמַר", "לָהּ", "עַל", "יְדֵי", "תּוּרְגְּמָן."]) ∧
    (meets direct understood ≠ understood ↔ understood = true ∧ direct = false) := by
  refine ⟨by decide, ?_⟩
  cases direct <;> cases understood <;> decide

end Talmud.UnderstoodWithoutInterpreter
