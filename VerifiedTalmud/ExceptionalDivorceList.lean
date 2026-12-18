import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalDivorceList
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:3.
MODELING: Model the cited list of exceptions requiring a document and Akiva's additions. Leave the subsequent application to ignorance separate. -/

def basic (married : Prop) := married

def added (p : Person) (married : Prop) (sister : Prop) (brothersWife : Prop) := p=Person.akiva ∧ (married ∨ sister ∨ brothersWife)

def attribution3 : List String := ["עַד", "כְּדוֹן", "בְּיוֹדַעַת", "שֶׁהִיא", "אֵשֶׁת", "אִישׁ.", "לֹא", "הָיְתָה", "יוֹדַעַת", "שֶׁהִיא", "אֵשֶׁת", "אִישׁ.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "קְטַנָּה", "שֶׁהִשִּׂיאָהּ", "אָבִיהָ.", "נִתְגָּרְשָׁה", "וְהָלְכָה", "וְהִשִּׂיאָה", "אֶת", "עַצְמָהּ.", "וְאָמַר", "רִבִּי", "אִילָא.", "תַּנֵּי", "תַּמָּן.", "כָּל", "הַעֲרָיוֹת", "אֵינָן", "צְרִיכוֹת", "הִימֶּינּוּ", "גֵט", "חוּץ", "מֵאֵשֶׁת", "אִישׁ", "בִּלְבָד.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "אַף", "אֲחוֹת", "אִשְׁתּוֹ", "וְאֵשֶׁת", "אָחִיו.", "שַׁנְיָיא", "הִיא", "תַּמָּן", "בֵּין", "שֶׁהִיא", "יוֹדַעַת", "בֵּין", "שֶׁאֵינָהּ", "יוֹדַעַת.", "וְהָכָא", "לֹא", "שַׁנְיָיא", "בֵּין", "שֶׁהִיא", "יוֹדַעַת", "בֵּין", "שֶׁאֵינָהּ", "יוֹדַעַת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((attribution3.drop 24).take 2 = ["רִבִּי", "אִילָא."]) else
  false

theorem extentOfAdditions (married : Prop) (sister : Prop) (brothersWife : Prop) : (participant «rabbi-ila-jerusalem» = true) ∧
    (¬(added Person.akiva married sister brothersWife ↔ basic married) ↔ ¬married ∧ (sister ∨ brothersWife)) := by
  refine ⟨by decide, ?_⟩
  unfold basic added at *
  grind

theorem removingOneGround (married : Prop) (sister : Prop) (brothersWife : Prop) : (participant «rabbi-ila-jerusalem» = true) ∧
    ((added Person.akiva married sister brothersWife ↔ added Person.akiva married False brothersWife) ↔ ¬sister ∨ married ∨ brothersWife) := by
  refine ⟨by decide, ?_⟩
  unfold added at *
  grind

end Talmud.ExceptionalDivorceList
