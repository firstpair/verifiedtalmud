import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AtonementRefusal
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:6:6.
MODELING: Model Zeira’s repentance condition for a prohibition separately from the statement about a positive commandment. Hananiah son of Hillel’s analogy treats refusal as ineffective against the Day. Combine these as independent filters, not a ruling on all atonement. -/

def passes (speaker : Person) (negative repent : Prop) :=
 speaker=«rav-zera» ∧ (negative → repent)
def refusalBlocks (speaker : Person) (day refusal : Prop) :=
 speaker=«rebbi-hananiah-b-rebbi-hillel» ∧ refusal ∧ ¬day

def attribution6 : List String := ["עֲשֵׂה", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "עָשָׂה", "תְשׁוּבָה.", "לֹא", "תַעֲשֶׂה.", "רִבִּי", "שְׁמוּאֵל", "בְשֵׁם", "רִבִּי", "זֵעוּרָא.", "וְהוּא", "שֶׁעָשָׂה", "תְשׁוּבָה.", "הָאוֹמֵר.", "אֵין", "עוֹלָה", "מְכַפֶּרֶת.", "אֵין", "עוֹלָה", "מְכַפֶּרֶת", "עָלַי.", "מְכַפֶּרֶת", "הִיא.", "אֵי", "אֶיפְשִׁי", "שֶׁתְּכַפֵּר", "לִי.", "אֵינָהּ", "מְכַפֶּרֶת", "לוֹ", "עַל", "כָּרְחוֹ.", "אֵין", "יוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר.", "מְכַפֶּרֶת", "הִיא.", "[אֵי]", "אֶיפְשִׁי", "שֶׁיְּכַפֵּר", "לִי.", "מְכַפֵּר", "הוּא", "לֹו", "עַל", "כּוֹרְחוֹ.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִלֵּל.", "לָא", "כוֹלָא", "מִן", "הָדֵין", "בַּר", "נַשָּׂא", "מֵימוֹר", "לְמַלְכָּא.", "לֵית", "אַתְּ", "מֶלֶךְ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-samuel» then decide ((attribution6.drop 9).take 2 = ["רִבִּי", "שְׁמוּאֵל"]) else
  if p = «rebbi-hillel» then decide ((attribution6.drop 55).take 2 = ["דְּרִבִּי", "הִלֵּל."]) else
  false

theorem onDay (n r f : Prop) : (participant «rebbi-samuel» = true ∧
     participant «rebbi-hillel» = true) ∧
    (¬refusalBlocks «rebbi-hananiah-b-rebbi-hillel» True f ∧ ¬passes «rav-zera» n r ↔ n ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold passes refusalBlocks at *
  grind

theorem gap (n r f : Prop) : (participant «rebbi-samuel» = true ∧
     participant «rebbi-hillel» = true) ∧
    (passes «rav-zera» n r ∧ refusalBlocks «rebbi-hananiah-b-rebbi-hillel» False f ∧ ¬refusalBlocks «rebbi-hananiah-b-rebbi-hillel» True f ↔ f ∧ (¬n ∨ r)) := by
  refine ⟨by decide, ?_⟩
  unfold passes refusalBlocks at *
  grind

end Talmud.AtonementRefusal
