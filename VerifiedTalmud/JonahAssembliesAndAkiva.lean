import VerifiedTalmud.Catalog
/-! 5:1:3. Each heading assigned to Akiva precedes the alternative, whose two terms both follow the change of speaker. Count the distinct heading positions on each side of the attribution, without identifying a heading with a historical volume. -/
namespace Talmud.JonahAssembliesAndAkiva
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹנָה.", "כְּתִיב", "לָכֵן", "אֲחַלֶּק", "לוֹ", "בָרַבִּים", "וְאֶת", "עֲצוּמִים", "יְחַלֵּק", "שָׁלָל.", "זֶה", "רִבִּי", "עֲקִיבָה", "שֶׁהִתְקִין", "מִדְרַשׁ", "הֲלָכוֹת", "וְהַגָּדוֹת.", "וְיֵשׁ", "אוֹמְרִים.", "אֵילּוּ", "אַנְשֵׁי", "כְנֶסֶת", "הַגְּדוֹלָה.", "מַה", "שֶׁהִתְקִין", "זֶה", "כְלָלִין", "וּפְרָטִין."]

def curriculum : List Nat := [16, 17, 18]
def alternative : List Nat := [28, 29]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹנָה."]) else
  if p = «rabbi-akiva» then decide ((words.drop 13).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 7 = ["זֶה", "רִבִּי", "עֲקִיבָה", "שֶׁהִתְקִין", "מִדְרַשׁ", "הֲלָכוֹת", "וְהַגָּדוֹת."] ∧
     (words.drop 19).take 2 = ["וְיֵשׁ", "אוֹמְרִים."]) ∧
    (curriculum.all (· < 19) = true ∧ alternative.all (· > 19) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 4 = ["אֵילּוּ", "אַנְשֵׁי", "כְנֶסֶת", "הַגְּדוֹלָה."] ∧
     (words.drop 28).take 2 = ["כְלָלִין", "וּפְרָטִין."]) ∧
    ((curriculum ++ alternative).Nodup ∧ curriculum.length = alternative.length + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JonahAssembliesAndAkiva
