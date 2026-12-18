import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LodDirection
open Catalog
set_option autoImplicit false

def service (p : Person) (a b : Nat) (r : Prop) := p=«rabbi-yose-b-chanina» ∧ ((r ↔ a≠b))

def attribution4 : List String := ["תַּנֵּי.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "כְּדֶרֶךְ", "הֲלִיכָתָהּ", "אֵין", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "שֶׁלֹּא", "כְדֶרֶךְ", "הֲלִיכָתָהּ", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְשַׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "בְּקָפֶּנְדָּרְיָא", "אֵין", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "בַּסִילִקֵי", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָה.", "אָגְרָהּ", "מִיכָּא", "לְלוֹד", "וְאִינְסִיבַת", "אַנְגָּרֵיָא", "לְלוֹד.", "אֵין", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר.", "מִיכָּא", "לְלוֹד", "וְאִינְסִיבַת", "אַנְגָּרֵיָא", "לְצוֹר.", "חַיָיב", "לְהַעֲמִיד", "לוֹ", "חֲמוֹר", "אַחֵר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((attribution4.drop 1).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר."]) else
  if p = «rabbi-abahu» then decide ((attribution4.drop 22).take 3 = ["אָמַר", "רִבִּי", "אַבָּהוּ"]) else
  false

theorem change (a b c : Nat) (r s : Prop) (x : service «rabbi-yose-b-chanina» a b r) (y : service «rabbi-yose-b-chanina» a c s) (q : ¬(r ↔ s)) : (participant «rabbi-shimon-b-elazar» = true ∧
     participant «rabbi-abahu» = true) ∧
    (b≠c ∧ (a=b ∨ a=c)) := by
  refine ⟨by decide, ?_⟩
  unfold service at *
  grind

theorem chain (a b c : Nat) (x : service «rabbi-yose-b-chanina» a b False) (y : service «rabbi-yose-b-chanina» b c True) : (participant «rabbi-shimon-b-elazar» = true ∧
     participant «rabbi-abahu» = true) ∧
    (service «rabbi-yose-b-chanina» a c True ∧ ¬service «rabbi-yose-b-chanina» c a False) := by
  refine ⟨by decide, ?_⟩
  unfold service at *
  grind

end Talmud.LodDirection
