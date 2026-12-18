import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DocumentSecurity
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:2.
MODELING: Yohanan treats a document lacking property security as remitted. Compare the question's pledge analogy for every document with a version confined to secured ones. -/

def caseRule (p : Person) (document : Prop) (security : Prop) (remitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ document ∧ ¬security ∧ remitted

def pledge (document : Prop) (remitted : Prop) := document → ¬remitted

def restricted (document : Prop) (security : Prop) (remitted : Prop) := document ∧ security → ¬remitted

def attribution2 : List String := ["הלכה:", "הַשְׁבִיעִית", "מְשַׁמֶּטֶת", "כו׳.", "נִיחָא", "שֶׁלֹּא", "בִשְׁטָר.", "בִּשְׁטָר", "וְיֵעָשֶׂה", "כְמִלְוָה", "עַל", "הַמַּשְׁכּוֹן", "וְלֹא", "יְהֵא", "מְשַׁמֵּט.", "אָמַר", "רִבִּי", "יוֹחָנָן", "תִּיפְתָּר", "בִּשְׁטָר", "שֶׁאֵין", "בּוֹ", "אֲחֵרָיוּת", "נְכָסִים", "וּכְרִבִּי", "מֵאִיר.", "אָתָא", "עוֹבְדָּא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "בִּשְׁטָר", "שֶׁאֵין", "בּוֹ", "אֲחֵרָיוּת", "נְכָסִים", "וְהוֹרֵי", "מְשַׁמֵּט.", "אָמַר.", "מִפְּנֵי", "שֶׁאָנוּ", "לְמֵידִין", "מִן", "הַהֲלָכָה", "אָנוּ", "עוֹשִׂין", "אוֹתוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution2.drop 24).take 2 = ["וּכְרִבִּי", "מֵאִיר."]) else
  false

theorem refiningTheAnalogy (document : Prop) (security : Prop) (remitted : Prop) : (participant «rabbi-meir» = true) ∧
    (caseRule «rabbi-yochanan-b-napacha» document security remitted → ¬pledge document remitted ∧ restricted document security remitted) := by
  refine ⟨by decide, ?_⟩
  unfold caseRule pledge restricted at *
  grind

theorem onlyPossibleCountercase (document : Prop) (security : Prop) (remitted : Prop) : (participant «rabbi-meir» = true) ∧
    (restricted document security remitted → (¬pledge document remitted ↔ caseRule «rabbi-yochanan-b-napacha» document security remitted)) := by
  refine ⟨by decide, ?_⟩
  unfold caseRule pledge restricted at *
  grind

end Talmud.DocumentSecurity
