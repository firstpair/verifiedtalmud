import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChallahExpansion
open Catalog
set_option autoImplicit false

def extension (p : Person) (w b o : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (w ∨ b ∨ o)

def attribution2 : List String := ["הלכה:", "כְּתִיב", "וְהָיָה", "בַּאֲכָלְכֶם", "מִלֶּחֶם", "הָאָרֶץ", "תָּרִימוּ", "תְרוּמָה", "לַיי.", "הָיִיתִי", "אוֹמֵר.", "יְהוּ", "כָל", "הַדְּבַרִים", "חַיָיבִין", "בַּחַלָּה.", "תַּלְמוּד", "לוֹמַר", "מִלֶּחֶם.", "וְלֹא", "כָל", "לֶחֶם.", "אִם", "מִלֶּחֶם", "לֹא", "כָל", "לֶחֶם.", "אֵין", "לִי", "אֶלָּא", "לְחִטִּים", "וְלִשְׂעוֹרִים", "בִּלְבַד.", "[שְׁאָר", "מִינִין", "מְנַיִין.]", "תַּלְמוּד", "לוֹמַר", "רֵאשִׁית", "עֲרִיסוֹתֵיכֶם", "רִיבָה.", "וְרִיבָה", "אֶת", "הַכֹּל.", "רִבִּי", "יוֹסֵה", "בְשֵׂם", "רִבִּי", "שִׂמְעוֹן", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "כֵּן.", "רִבִּי", "יוֹנָה", "רִבִּי", "זְעוּרָא", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "רִבִּי", "יִשְׁמָעֵאל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 44).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution2.drop 46).take 3 = ["בְשֵׂם", "רִבִּי", "שִׂמְעוֹן"]) else
  if p = «rabbi-yonah» then decide ((attribution2.drop 53).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rav-zera» then decide ((attribution2.drop 55).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution2.drop 57).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem extra (w b o : Prop) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((extension «rabbi-yishmael-b-elisha» w b o ∧ ¬(w ∨ b)) ↔ o ∧ ¬w ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold extension at *
  grind

theorem limit (w b o : Prop) (x : extension «rabbi-yishmael-b-elisha» w b o) (a : ¬o) (h : ¬w) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (b ∧ ¬ extension «rabbi-yishmael-b-elisha» w False o) := by
  refine ⟨by decide, ?_⟩
  unfold extension at *
  grind

end Talmud.ChallahExpansion
