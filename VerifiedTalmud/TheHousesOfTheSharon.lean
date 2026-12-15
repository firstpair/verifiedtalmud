import VerifiedTalmud.Catalog
/-! 8:7:3. Restrict the test to the house ground. Follow the indexed tannaitic reading under the introductory teaching formula. Count two renewals per complete sabbatical cycle. The accompanying prayer concerns safety and supplies no further exemption. -/
namespace Talmud.TheHousesOfTheSharon
open Catalog

def words : List String := ["תַּנֵּי", "רִבִּי", "אֶלְעָזָר", "אוֹמֵר.", "אַף", "אַנְשֵׁי", "הַשָּׁרוֹן", "לֹא", "הָיוּ", "חוֹזְרִין.", "שֶׁהֵן", "מִתְחַדְּשִׁין", "פַּעֲמַיִים", "בַּשָׁבוּעַ.", "אַף", "כֹּהֵן", "גָּדוֹל", "הָיָה", "מִתְפַּלֵּל", "עֲלֵיהֶן", "בְּיוֹם", "הַכִּיפּוּרִים", "שֶׁלֹּא", "יֵיעָשׂוּ", "בָּתֵּיהֶן", "קִבְרֵיהֶן."]

abbrev renewals (cycles : Nat) := 2 * cycles
abbrev returns (usualGround sharon : Bool) := usualGround && !sharon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 1).take 2 = ["רִבִּי", "אֶלְעָזָר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 10 = ["תַּנֵּי", "רִבִּי", "אֶלְעָזָר", "אוֹמֵר.", "אַף", "אַנְשֵׁי", "הַשָּׁרוֹן", "לֹא", "הָיוּ", "חוֹזְרִין."]) ∧
    ((returns g false ≠ returns g true) ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 10).take 4 = ["שֶׁהֵן", "מִתְחַדְּשִׁין", "פַּעֲמַיִים", "בַּשָׁבוּעַ."] ∧
     (words.drop 22).take 4 = ["שֶׁלֹּא", "יֵיעָשׂוּ", "בָּתֵּיהֶן", "קִבְרֵיהֶן."]) ∧
    (renewals (n+1) = renewals n + 2 ∧ renewals 2 = 4) := by
  refine ⟨by decide, ?_⟩
  unfold renewals
  omega

end Talmud.TheHousesOfTheSharon
