import VerifiedTalmud.Catalog
/-! 5:5:4. Count each priest once. One priest stood in place and the other walked around. Either is acceptable. -/
namespace Talmud.TwoPriestsWhoFled
open Catalog

def words : List String := ["שְׁנֵי", "כֹהֲנִים", "בָּרְחוּ", "בַפּוֹלֶמוֹסִיּוֹת.", "אֶחָד", "אוֹמֵר.", "עוֹמֵד", "הָיִיתִי", "וּמְחַטֵּא.", "וְאֶחָד", "אוֹמֵר.", "מְהַלֵּךְ", "הָיִיתִי", "וּמְחַטֵּא.", "אָמַר", "רִבִּי", "יוּדָן.", "הָדָא", "אָמְרָה.", "מָאן", "דַּעֲבַד", "הָכֵין", "לָא", "חֲשַׂשׂ.", "וּמַאן", "דַּעֲבַד", "הָכֵין", "לָא", "חֲשַׂשׂ."]

abbrev valid (standing walking : Bool) := standing || walking

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 15).take 2 = ["רִבִּי", "יוּדָן."]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 0).take 4 = ["שְׁנֵי", "כֹהֲנִים", "בָּרְחוּ", "בַפּוֹלֶמוֹסִיּוֹת."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s w : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 24).take 5 = ["וּמַאן", "דַּעֲבַד", "הָכֵין", "לָא", "חֲשַׂשׂ."]) ∧
    (valid s w = false ↔ s = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.TwoPriestsWhoFled
