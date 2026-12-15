import VerifiedTalmud.Catalog
/-! 4:3:5. Eligibility is fixed at the declaration of jealousy: the first flag marks that he had another wife and children then, the second that he still has them at the seclusion. Having them at the warning suffices. Without another wife and children at the warning she was already barred, whatever happened later. The Sages agree with Rebbi Eleazar, taken to be Rabbi Elazar ben Shammua of the Mishnah. -/
namespace Talmud.WifeAndChildrenAtTheWarning
open Catalog

def words : List String := ["מוֹדִין", "חֲכָמִים", "לְרִבִּי", "אֶלְעָזָר", "שֶׁאִם", "הָיוּ", "לוֹ", "אִשָּׁה", "וּבָנִים", "שֶׁהִיא", "שׁוֹתָה", "וְנוֹטֶלֶת", "כְּתוּבָּה.", "הָיָה", "לוֹ", "אִשָּׁה", "וּבָנִים", "וּמֵתוּ", "בֵּין", "קִינּוּי", "לִסְתִּירָה", "כְּבָר", "נִרְאֵית", "לִשְׁתּוֹת.", "לא", "הָיָה", "לוֹ", "אִשָּׁה", "וּבָנִים", "וּמֵתוּ", "בֵּין", "קִינּוּי", "לִסְתִּירָה", "כְּבָר", "נִרְאֵית", "שֶׁלֹּא", "לִשְׁתּוֹת."]

abbrev drinks (hadAtWarning hasAtSeclusion : Bool) : Bool := hadAtWarning
abbrev agreedWith (p : Person) : Bool := decide (p = «rabbi-elazar-b-shamua»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 2).take 2 = ["לְרִבִּי", "אֶלְעָזָר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 21).take 3 = ["כְּבָר", "נִרְאֵית", "לִשְׁתּוֹת."]) ∧
    (drinks true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 33).take 4 = ["כְּבָר", "נִרְאֵית", "שֶׁלֹּא", "לִשְׁתּוֹת."]) ∧
    (agreedWith «rabbi-elazar-b-shamua» = true ∧ drinks false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WifeAndChildrenAtTheWarning
