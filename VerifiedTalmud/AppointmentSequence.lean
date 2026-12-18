import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AppointmentSequence
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:1:4.
MODELING: Use the report's temporal sequence. Number events in strict order except that the appeal to the teachers can coincide with acceptance. No causal claim beyond the narrative. -/

def sequenceOf (a b : Person) (appeal accepted appointed rebuke lost : Nat) := a=«shemaya-the-teacher» ∧ b=«avtalyon» ∧ appeal≤accepted ∧ accepted<appointed ∧ appointed<rebuke ∧ rebuke<lost

def attribution4 : List String := ["אַף", "עַל", "פִּי", "שֶׁהָיָה", "יוֹשֵׁב", "וְדוֹרֵשׁ", "לָהֶן", "כָּל", "הַיּוֹם", "לֹא", "קִיבְּלוּ", "מִמֶּנּוּ", "עַד", "שֶׁאָמַר", "לָהֶן.", "יָבוֹא", "עָלַי", "כָּךְ", "שָׁמַעְתִּי", "מִשְּׁמַעְיָה", "וְאַבְטַלְיוֹן.", "כֵּיוָן", "שֶׁשָּׁמְעוּ", "מִמֶּנּוּ", "כֵן", "עָמְדוּ", "וּמִינוּ", "אוֹתוֹ", "נְשִׂיא", "עֲלֵיהֶן.", "כֵּיוָן", "שֶׁמִּינוּ", "אוֹתוֹ", "נְשִׂיא", "עֲלֵיהֶן", "הִתְחִיל", "מְקֶנְתְּרָן", "בִּדְבָרִים", "וְאוֹמֵר.", "מִי", "גָרַם", "לָכֶם", "לְצָרֵךְ", "לַבַּבְלִי", "הַזֶּה.", "לֹא", "עַל", "שֶׁלֹּא", "שִׁימַּשְׁתֶּם", "לִשְׂנֵי", "גְדוֹלֵי", "עוֹלָם", "לִשְׁמַעְיָה", "וְאַבְטַלְיוֹן", "שֶׁהָיוּ", "יוֹשְׁבִין", "אֶצְלֵכֶם.", "כֵּיוָן", "שְׁקִינְתְּרָן", "בִּדְבָרִים", "נֶעֶלְמָה", "הֲלָכָה", "מִמֶּנּוּ."]

def participant (p : Person) : Bool :=
  if p = «hillel» then decide ((attribution4.drop 43).take 2 = ["לַבַּבְלִי", "הַזֶּה."]) else
  false

theorem earliestEndpoint (appeal : Nat) (accepted : Nat) (appointed : Nat) (rebuke : Nat) (lost : Nat) : (participant «hillel» = true) ∧
    (sequenceOf «shemaya-the-teacher» «avtalyon» appeal accepted appointed rebuke lost → appeal+3≤lost) := by
  refine ⟨by decide, ?_⟩
  unfold sequenceOf at *
  grind

theorem tightReconstruction (appeal : Nat) (accepted : Nat) (appointed : Nat) (rebuke : Nat) (lost : Nat) : (participant «hillel» = true) ∧
    (sequenceOf «shemaya-the-teacher» «avtalyon» appeal accepted appointed rebuke lost → appeal+3=lost → accepted=appeal ∧ appointed=appeal+1 ∧ rebuke=appeal+2) := by
  refine ⟨by decide, ?_⟩
  unfold sequenceOf at *
  grind

end Talmud.AppointmentSequence
