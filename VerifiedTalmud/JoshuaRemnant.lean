import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.JoshuaRemnant
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:18.
MODELING: Read Yohanan’s exception inclusively with Joshua a member of the reported eighty thousand. This is internal narrative arithmetic. -/

def account (p : Person) (survivors : Nat) (lost : Nat) := p=«rabbi-yochanan-b-napacha» ∧ survivors+lost=80000

def exceptional (p : Person) (survivors : Nat) := p=«joshua-the-high-priest» ∧ survivors=1

def attribution18 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "שְׁמוֹנִים", "אֶלֶף", "פִּירְחֵי", "כְהוּנָּה", "בָּרְחוּ", "לָהֶם", "לְתוֹךְ", "קַלְתּוּתִים", "שֶׁלְבֵּית", "הַמִּקְדָּשׁ.", "וְכוּלְּהֹם", "נִשְׂרְפוּ.", "וּמִכּוּלָּם", "לֹא", "נִשְׁתַּיֵיר", "אֶלָּא", "יְהוֹשֻׁעַ", "בֶּן", "יְהוֹצָדָק", "הַכֹּהֵן", "הַגָּדוֹל.", "שֶׁנֶּאֱמַר", "הֲלֹא", "זֶה", "אוּד", "מוּצָּל", "מֵאֵשׁ."]

def participant (p : Person) : Bool :=
  if p = «joshua-the-high-priest» then decide ((attribution18.drop 19).take 5 = ["יְהוֹשֻׁעַ", "בֶּן", "יְהוֹצָדָק", "הַכֹּהֵן", "הַגָּדוֹל."]) else
  if p = «zechariah» then decide ((attribution18.drop 25).take 5 = ["הֲלֹא", "זֶה", "אוּד", "מוּצָּל", "מֵאֵשׁ."]) else
  false

theorem residualCount (survivors : Nat) (lost : Nat) : (participant «joshua-the-high-priest» = true ∧
     participant «zechariah» = true) ∧
    (account «rabbi-yochanan-b-napacha» survivors lost → exceptional «joshua-the-high-priest» survivors → lost=79999) := by
  refine ⟨by decide, ?_⟩
  unfold account exceptional at *
  grind

theorem noExtraException (survivors : Nat) (lost : Nat) : (participant «joshua-the-high-priest» = true ∧
     participant «zechariah» = true) ∧
    (account «rabbi-yochanan-b-napacha» survivors lost → 79999≤lost → (exceptional «joshua-the-high-priest» survivors ↔ survivors≠0)) := by
  refine ⟨by decide, ?_⟩
  unfold account exceptional at *
  grind

end Talmud.JoshuaRemnant
