import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AstrologerTwoExplanations
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:9:14.
MODELING: Use the story's explanations of the setback and deliverance as separate sufficient conditions within the narrative. No universal claims about conduct or divination. -/

def links (hesitation : Prop) (trust : Prop) (fall : Prop) (rescue : Prop) := (hesitation → fall) ∧ (trust → rescue)

def attribution14 : List String := ["רִבִּי", "חוּנָה", "מִשְׁתָּעֵי", "הָדֵין", "עוֹבָדָא.", "חַד", "גִּיּוּר", "הֲוָה", "אִיסְטְרוֹלוֹגוֹס.", "חַד", "זְמַן", "אֲתַא", "בָּעֵי", "מֵיפּוּק.", "אֲמַר.", "כְּדוֹן", "נָפְקִין.", "חָזַר", "וָמַר.", "כְּלוּם", "אִידַבְקָת", "בְּהָדָא", "אוּמְתָא", "קַדִּישְׁתָּא", "לָא", "לָמֶיפְרוֹשׁ", "מִן", "אִילֵּין", "מִילַּיָיא.", "נֵיפּוּק", "עַל", "שְׁמֵיהּ", "דְּבָרְיָין.", "קְרִיב", "לְמַכְסָה", "וְהַב", "לֵהּ", "חַמְרָא", "וְאָכְלָה.", "מָאן", "גָּרַם", "לֵיהּ", "דְּיִפֹּל.", "בְּגִין", "דְּהִרְהֵר.", "מָאן", "גָּרַם", "לֵיהּ", "דְּאִישְׁתֵּיזִיב.", "בְּגִין", "דְּאִיתְרְחֶץ", "עַל", "בָּרְיֵיהּ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((attribution14.drop 0).take 2 = ["רִבִּי", "חוּנָה"]) else
  false

theorem mixedResult (hesitation : Prop) (trust : Prop) (fall : Prop) (rescue : Prop) : (participant «rebbi-huna» = true) ∧
    (links hesitation trust fall rescue → hesitation → trust → fall ∧ rescue ∧ ¬(rescue → ¬fall)) := by
  refine ⟨by decide, ?_⟩
  unfold links at *
  grind

theorem asymmetricReconstruction (hesitation : Prop) (trust : Prop) (fall : Prop) (rescue : Prop) : (participant «rebbi-huna» = true) ∧
    (fall → ¬rescue → links hesitation trust fall rescue → ¬trust ∧ links True False fall rescue ∧ links False False fall rescue) := by
  refine ⟨by decide, ?_⟩
  unfold links at *
  grind

end Talmud.AstrologerTwoExplanations
