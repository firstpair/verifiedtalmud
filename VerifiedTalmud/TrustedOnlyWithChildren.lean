import VerifiedTalmud.Catalog
/-! 15:10:3. The first flag marks a woman with children, the second a claim about her levir rather than her sister. Without children she gains by the claim and is not believed. Rebbi Yose is taken to be rabbi-yose-b-zevida by the project’s convention. With children she gains nothing and is believed, whether the claim is about her levir or her sister. -/
namespace Talmud.TrustedOnlyWithChildren
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵה.", "מַתְנִיתָא", "אָמְרָה", "כֵן", "שֶׁלֹּא", "עָשׂוּ", "[זְכָרִים]", "כִּנְקֵיבוֹת.", "דְּתַנִינָן", "[תַּמָּן].", "שֶׁאֵינָהּ", "נֶאֱמֶנֶת", "לוֹמַר.", "מֵת", "יְבָמִי.", "תִּנָּשֵׂא.", "וְלֹא", "מֵתָה", "אֲחוֹתִי.", "שֶׁתִּכָּנֵס", "לְבֵיתָהּ.", "מִפְּנֵי", "שֶׁאֵין", "לָהּ", "בָנִים.", "הָא", "אִם", "יֵשׁ", "לָהּ", "בָּנִים", "נֶאֱמֶנֶת."]

abbrev trusted (hasChildren aboutLevir : Bool) : Bool := hasChildren

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 23).take 4 = ["מִפְּנֵי", "שֶׁאֵין", "לָהּ", "בָנִים."]) ∧
    (trusted false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 27).take 6 = ["הָא", "אִם", "יֵשׁ", "לָהּ", "בָּנִים", "נֶאֱמֶנֶת."]) ∧
    (trusted true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TrustedOnlyWithChildren
