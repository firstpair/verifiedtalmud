import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.VesselAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:4:8.
MODELING: Model the suggested transfer from sufficient cleansing for teruma to the other case, conditional on comparable severity and absence of the voluntary acceptance qualification. -/

def transfer (three : Prop) (other : Prop) (ranking : Prop) (voluntary : Prop) := three ∧ ranking ∧ ¬voluntary → other

def attribution8 : List String := ["תַּנֵּי", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל", "קְדֵירָה", "שֶׁבִּישֵּׁל", "בָּהּ", "תְּרוּמָה", "מַגְעִילָהּ", "בְּחַמִּין", "שְׁלֹשָׁה", "פְעָמִים", "וְדַיּוֹ.", "אָמַר", "רִבִּי", "בָּא", "וְאֵין", "לְמֵידִין", "מִמֶּנָּהּ", "לְעִנְיָין", "נְבֵילָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "קְשִׁייתָהּ", "קוֹמֵי", "רִבִּי", "בָּא", "תְּרוּמָה", "בַּעֲוֹן", "מִיתָה", "וּנְבֵילָה", "בְּלֹא", "תַעֲשֶׂה", "וְאַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "לִי", "כְּמָאן", "דְּאָמַר", "מֵאֵילֵיהֶן", "קִיבְּלוּ", "עֲלֵיהֶן", "אֶת", "הַמַּעְשְׂרוֹת."]

def participant (p : Person) : Bool :=
  if p = «rebbi-halaphta-b-shal» then decide ((attribution8.drop 1).take 4 = ["רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל"]) else
  if p = «rabbi-abba» then decide ((attribution8.drop 14).take 3 = ["אָמַר", "רִבִּי", "בָּא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution8.drop 23).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem failureOfTransfer (three : Prop) (other : Prop) (ranking : Prop) (voluntary : Prop) : (participant «rebbi-halaphta-b-shal» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (three → ranking → ¬other → (transfer three other ranking voluntary ↔ voluntary)) := by
  refine ⟨by decide, ?_⟩
  unfold transfer at *
  grind

theorem rankObjection (three : Prop) (other : Prop) (ranking : Prop) (voluntary : Prop) : (participant «rebbi-halaphta-b-shal» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (three → ¬other → ¬voluntary → transfer three other ranking voluntary → ¬ranking) := by
  refine ⟨by decide, ?_⟩
  unfold transfer at *
  grind

end Talmud.VesselAnalogy
