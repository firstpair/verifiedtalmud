import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PairwisePractice
open Catalog

/- SOURCE: Jerusalem Terumot 3:1:6.
MODELING: Each report is a constraint on choice among the named alternatives. Transitivity and contraction are additional hypotheses, made explicit. Yonatan denotes only the unqualified name in this passage. -/

def pairs (p : Person → Person → Prop) (a b c : Person) := p b a ∧ p c b
def firstReport (source : Person) (p : Person → Person → Prop) :=
  source = «rabbi-yochanan-b-napacha» ∧
  pairs p «rabbi-meir» «shimon-bar-yochai» «rabbi-yehudah-b-ilai» ∧
  p «rabbi-yehudah-b-ilai» «rabbi-meir»
def triple (via source winner : Person) :=
  via = «rebbi-abba-b-jacob-b-idi» ∧ source = «rabbi-yonatan» ∧ winner = «rabbi-yehudah-b-ilai»

def attribution6 : List String := ["רִבִּי", "זְעִירָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "רִבִּי", "מֵאִיר", "וְרִבִּי", "שִׁמְעוֹן", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן.", "רִבִּי", "שִׁמְעוֹן", "וְרִבִּי", "יוּדָה", "הֲלָכָה", "כְרִבִּי", "יוּדָה.", "וְאֵין", "צָרִיךְ", "לוֹמַר", "רִבִּי", "מֵאִיר", "וְרִבִּי", "יְהוּדָה", "שֶׁהֲלָכָה", "כְרִבִּי", "יְהוּדָה.", "רִבִּי", "בָּא", "בַּר", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יוֹנָתָן", "רִבִּי", "מֵאִיר", "וְרִבִּי", "שִׁמְעוֹן", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן.", "רִבִּי", "שִׁמְעוֹן", "וְרִבִּי", "יוּדָה", "הֲלָכָה", "כְרִבִּי", "יוּדָה.", "וְאֵין", "צָרִיךְ", "לוֹמַר", "רִבִּי", "מֵאִיר", "וְרִבִּי", "יְהוּדָה", "וְרִבִּי", "שִׁמְעוֹן", "הֲלָכָה", "כְרִבִּי", "יְהוּדָה.", "וּמִינָהּ", "אַתְּ", "שְׁמַע", "רִבִּי", "יוּדָה", "וְרִבִּי", "שִׁמְעוֹן", "הֲלָכָה", "כְרִבִּי", "יוּדָה."]

def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((attribution6.drop 2).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  false

theorem transitiveCompletion (p : Person → Person → Prop)
    (tr : ∀ x y z, p x y → p y z → p x z) :
    (participant «rav-zera» = true ∧
     participant «rabbi-yaakov-b-idi» = true) ∧
    (firstReport «rabbi-yochanan-b-napacha» p ↔
    pairs p «rabbi-meir» «shimon-bar-yochai» «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun h => h.2.1,fun h => ⟨rfl,h,tr _ _ _ h.2 h.1⟩⟩

theorem missingStep : (participant «rav-zera» = true ∧
     participant «rabbi-yaakov-b-idi» = true) ∧
    (∃ p, pairs p «rabbi-meir» «shimon-bar-yochai» «rabbi-yehudah-b-ilai» ∧
    ¬ firstReport «rabbi-yochanan-b-napacha» p) := by
  refine ⟨by decide, ?_⟩
  refine ⟨fun x y => x = «shimon-bar-yochai» ∨ y = «shimon-bar-yochai»,
    ⟨Or.inl rfl,Or.inr rfl⟩, fun h => ?_⟩
  exact absurd h.2.2 (by decide)

theorem deletion (p : Person → Person → Prop) (winner : Person)
    (h : triple «rebbi-abba-b-jacob-b-idi» «rabbi-yonatan» winner)
    (stable : ∀ x, x = «rabbi-meir» ∨ x = «shimon-bar-yochai» → p winner x) :
    p «rabbi-yehudah-b-ilai» «shimon-bar-yochai» ∧
    p «rabbi-yehudah-b-ilai» «rabbi-meir» := by
  rw [h.2.2] at stable
  exact ⟨stable _ (Or.inr rfl), stable _ (Or.inl rfl)⟩

theorem tripleInsufficient :
    ∃ p : Person → Person → Prop,
      triple «rebbi-abba-b-jacob-b-idi» «rabbi-yonatan» «rabbi-yehudah-b-ilai» ∧
      p «shimon-bar-yochai» «rabbi-meir» ∧ ¬ p «rabbi-yehudah-b-ilai» «shimon-bar-yochai» := by
  exact ⟨fun x _ => x = «shimon-bar-yochai»,⟨rfl,rfl,rfl⟩,rfl,by decide⟩

end Talmud.PairwisePractice
