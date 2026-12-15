import VerifiedTalmud.Catalog
/-! 7:4:3. The flags mark that the work makes the plants yield more the next year and that we follow Rebbi Jehudah. Rebbi Joḥanan explains the apparent reversal: here the owner works the poor man’s share because it yields more the next year. The flags mark that the owner sows vegetables and that he fertilizes. Fertilizing would help only if he did not then sow vegetables and keep the poor away, which often happens. Rebbi Jehudah is the Tanna Rabbi Yehudah ben Ilai; Rebbi Joḥanan the Amora. -/
namespace Talmud.ThinningVinesReversedPosition
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "נִרְאֵית", "מוּחְלֶפֶת", "שִׁיטָּתוֹ", "שֶׁל", "רִבִּי", "יְהוּדָה.", "תַּמָּן", "הוּא", "אוֹמֵר", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "נוֹטְלָן", "וּמֵנִיחָן", "עַל", "הַגֶּדֶר", "וְהֶעָנִי", "בָּא", "וְנוֹטֵל", "אֶת", "שֶׁלּוֹ.", "וְכֹא", "הוּא", "אוֹמֵר", "הָכֵן.", "מִתּוֹךְ", "שֶׁהוּא", "מְעַכָּן", "הֵן", "עוֹשׂוֹת", "יוֹתֵר", "לַשָּׁנָה", "הַבָּאָה.", "וְאָמַר", "אוּף", "הָכָא", "מִכֵּיוָן", "שֶׁהוּא", "מַרְבְּעָהּ", "הִיא", "עוֹשָׂה", "יוֹתֵר", "לַֹשָּנָה", "הַבָּאָה.", "אָמַר", "לֵיהּ", "מָצוּי", "הוּא", "לְזוֹרְעָהּ", "יֶרֶק", "וּלְהַבְרִיחָהּ", "מִן", "הָעֲנִיִים."]

abbrev ownerMayTreat (helpsPoorNextYear yehudahView : Bool) : Bool := yehudahView && helpsPoorNextYear
abbrev fertilizingHelps (sowsVegetables fertilizes : Bool) : Bool := fertilizes && !sowsVegetables

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רִבִּי", "יְהוּדָה."]) else
  false

theorem textualCase (h y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 8 = ["מִתּוֹךְ", "שֶׁהוּא", "מְעַכָּן", "הֵן", "עוֹשׂוֹת", "יוֹתֵר", "לַשָּׁנָה", "הַבָּאָה."]) ∧
    (ownerMayTreat h y = true ↔ h = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases y <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 50).take 7 = ["מָצוּי", "הוּא", "לְזוֹרְעָהּ", "יֶרֶק", "וּלְהַבְרִיחָהּ", "מִן", "הָעֲנִיִים."]) ∧
    (fertilizingHelps s f = false ↔ s = true ∨ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.ThinningVinesReversedPosition
