import VerifiedTalmud.Catalog
/-! 10:5:4. The first flag marks membership in the group, the second other merit; members have no part in the World to Come whatever else holds. Rebbi Joḥanan of the Jerusalem Talmud is rabbi-yochanan-b-napacha; Joḥanan ben Qareaḥ (johanan-b-the-bald) is written with the prefix ש and is not listed. “They were traitors to the Eternal, for they produced foreign children”: the first flag marks betrayal, the second foreign children; the verse joins both. -/
namespace Talmud.JohanansGroupHasNoPortion
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "אָמַר.", "עֲדָתוֹ", "שֶׁלְּיוֹחָנָן", "בֶּן", "קָרֵחַ", "אֵין", "לָהֶן", "חֵלֶק", "לְעוֹלָם", "הַבָּא.", "מַה", "טַעַם.", "בַּיי", "בָּגָדוּ", "כִּי", "בָנִים", "זָרִים", "יָלָדוּ", "עַתָּה", "יֹאכְלֵם", "חוֹדֶשׁ", "אֶת", "חֶלְקֵיהֶם."]

abbrev worldToCome (inJohanansGroup otherwiseWorthy : Bool) : Bool := !inJohanansGroup && otherwiseWorthy
abbrev reason (betrayed foreignChildren : Bool) : Bool := betrayed && foreignChildren

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["עֲדָתוֹ", "שֶׁלְּיוֹחָנָן", "בֶּן", "קָרֵחַ", "אֵין", "לָהֶן", "חֵלֶק"]) ∧
    (worldToCome true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 6 = ["בַּיי", "בָּגָדוּ", "כִּי", "בָנִים", "זָרִים", "יָלָדוּ"]) ∧
    (reason true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.JohanansGroupHasNoPortion
